"""The steps of the agent job that are more than one command.

Shipped by the AI Software Factory. Protected content of the project: it
changes only through a change to the default branch that is itself verified
and approved.

Specification: adapter contract, section 4.2; model provider, sections 2, 4
and 5; github-and-ci.md, section 5.

    look        is there an earlier run with a successful claim for this run identifier?
    duplicate   write the report of a duplicate run
    order       read the work order, check it, and refuse the run unless everything matches
    package     make the change package from what the agent wrote, and scan it
    report      write agent-report.json

Uses the standard library and PyYAML. Holds no secret: the token of the agent
exists only in the step that runs the agent, which is not a step of this
script. `look` reads GitHub with the token of the job, which can only read;
the token is sent to GitHub and to nothing else, and it is never printed.

Nothing of what the model wrote is printed or copied into the report, except
the short text of an error. The report holds the fields of the result that
are numbers and names, never its text.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

import yaml

WORKFLOW = "factory-agent.yml"
CLAIM_STEP = "Claim the run"
REPORT_SCHEMA = "factory/agent-report/1"
JOB_MINUTES_CEILING = 120
MAX_PATCH_BYTES = 1024 * 1024
ERROR_TEXT_LIMIT = 500

RUN_ID = re.compile(r"RUN-\d{8}T\d{6}Z-[0-9a-f]{6}")
WORK_ORDER_ID = re.compile(r"WO-\d{8}T\d{6}Z-[0-9a-f]{6}")
TASK = re.compile(r"TASK-\d{4}")
COMMIT = re.compile(r"[0-9a-f]{40}")
NUMBER = re.compile(r"[1-9][0-9]{0,3}")
MODEL = re.compile(r"claude-[a-z0-9.-]{1,60}")
CREDENTIAL = re.compile(r"CRED-[a-z0-9][a-z0-9-]*-[1-9][0-9]*")
MODEL_KEY = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.:@\[\]-]{0,99}")
TOOL_NAME = re.compile(r"[A-Za-z0-9_.:-]{1,80}")
REPOSITORY = re.compile(r"[\w.-]+/[\w.-]+")

# The fields of the result of the agent that the report copies. Everything else stays in the job.
RESULT_VALUES = ("type", "subtype", "is_error", "num_turns", "session_id", "total_cost_usd", "duration_ms", "duration_api_ms",
                 "terminal_reason", "credential_expires_at")
RESULT_COUNTS = ("usage", "modelUsage")


class Refused(Exception):
    """The job must not go on. The text says why; it names no secret and no content of the model."""


# --------------------------------------------------------------------- helpers

def env(name: str) -> str:
    return os.environ.get(name, "")


def output(name: str, value: str) -> None:
    """Hand a value to the later steps of the job."""
    target = env("GITHUB_OUTPUT")
    if "\n" in value or "\r" in value:
        raise Refused(f"the value of {name} has more than one line")
    if target:
        with open(target, "a", encoding="utf-8", newline="\n") as file:
            file.write(f"{name}={value}\n")
    else:
        print(f"{name}={value}")


def write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8"))


def read_json(path: Path) -> Any:
    """The content of a JSON file, or None if it is missing or cannot be read."""
    try:
        return json.loads(path.read_bytes().decode("utf-8"))
    except (OSError, ValueError, UnicodeDecodeError):
        return None


def number(text: str, what: str) -> int:
    if not NUMBER.fullmatch(text):
        raise Refused(f"{what} is not a whole number between 1 and 9999")
    return int(text)


def checked_inputs() -> dict[str, Any]:
    """The inputs of the workflow, each in its form (adapter contract, 4.1)."""
    run_id = env("RUN_ID")
    if not RUN_ID.fullmatch(run_id):
        raise Refused("the input run_id is not the identifier of a run")
    turns, agent, job = (number(env(name), f"the input {name.lower()}") for name in ("TURNS", "AGENT_MINUTES", "JOB_MINUTES"))
    if job > JOB_MINUTES_CEILING:
        raise Refused(f"the input job_minutes is above the ceiling of {JOB_MINUTES_CEILING} minutes")
    if job < agent:
        raise Refused("the input job_minutes is smaller than agent_minutes")
    return {"run_id": run_id, "turns": turns, "agent_minutes": agent, "job_minutes": job}


# ------------------------------------------------------------------------ look

def api(path: str, token: str, base: str) -> Any:
    """One GET request to GitHub. The token goes into the header and nowhere else."""
    request = urllib.request.Request(f"{base}/{path}", method="GET", headers={
        "Accept": "application/vnd.github+json", "Authorization": f"Bearer {token}",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "factory-agent-job"})
    try:
        with urllib.request.urlopen(request, timeout=60) as answer:
            return json.loads(answer.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        raise Refused(f"GitHub answered {exc.code} for {path.split('?')[0]}") from None
    except (urllib.error.URLError, OSError, ValueError) as exc:
        raise Refused(f"GitHub could not be asked for {path.split('?')[0]}: {type(exc).__name__}") from None


def earlier_claim(run_id: str, own: str, get) -> int | None:
    """The platform run that already claimed this run identifier, or None.

    `get(path)` answers one GET request. Looks at every other platform run
    named `agent <run_id>` and, of each, at its first attempt only: a re-run
    never claims (adapter contract, 4.1 and 4.2).
    """
    title, page, found = f"agent {run_id}", 1, []
    while True:
        answer = get(f"actions/workflows/{WORKFLOW}/runs?event=workflow_dispatch&per_page=100&page={page}")
        runs = answer["workflow_runs"]
        found += [run for run in runs if run.get("display_title") == title and str(run["id"]) != str(own)]
        if len(runs) < 100:
            break
        page += 1
    for run in sorted(found, key=lambda r: (r.get("created_at", ""), r["id"])):
        jobs = get(f"actions/runs/{int(run['id'])}/attempts/1/jobs?per_page=100")["jobs"]
        for job in jobs:
            for step in job.get("steps") or []:
                if step.get("name") == CLAIM_STEP and step.get("conclusion") == "success":
                    return int(run["id"])
    return None


def look(args) -> int:
    inputs = checked_inputs()
    repository, token, own = env("REPOSITORY"), env("GH_TOKEN"), env("PLATFORM_RUN")
    if not REPOSITORY.fullmatch(repository) or not token or not own.isdigit():
        raise Refused("the job does not know its repository, its run or its token")
    base = (env("GITHUB_API_URL") or "https://api.github.com").rstrip("/") + f"/repos/{repository}"
    try:
        claimed = earlier_claim(inputs["run_id"], own, lambda path: api(path, token, base))
    except (KeyError, TypeError, ValueError) as exc:
        raise Refused(f"the answer of GitHub has another form than expected: {type(exc).__name__}") from None
    if claimed is None:
        print(f"no earlier run claimed {inputs['run_id']}")
    else:
        print(f"the platform run {claimed} claimed {inputs['run_id']} before; this run is a duplicate and runs nothing")
    output("duplicate", "false" if claimed is None else "true")
    return 0


def platform_run() -> dict[str, Any]:
    return {"id": int(env("PLATFORM_RUN")) if env("PLATFORM_RUN").isdigit() else None,
            "attempt": int(env("RUN_ATTEMPT")) if env("RUN_ATTEMPT").isdigit() else None}


def duplicate(args) -> int:
    write_json(Path(args.out) / "agent-report.json", {
        "schema": REPORT_SCHEMA, "run_id": env("RUN_ID"), "platform_run": platform_run(), "duplicate": True})
    print("report written: duplicate")
    return 0


# ----------------------------------------------------------------------- order

def safe_path(path: Any) -> bool:
    """A path of the allowlist as the record formats define it, and nothing Git could read as an option."""
    return (isinstance(path, str) and bool(path.strip()) and path == path.strip() and not path.startswith(("/", "-"))
            and ".." not in path.split("/") and not any(c in path for c in "\0\n\r\\") and ".git" not in path.split("/"))


def order_problem(order: Any, inputs: dict[str, Any], credential: str) -> str | None:
    """Why this work order may not be run by this job, or None if it may (adapter contract, 4.2, step 3).

    Checks the form of every field the job uses, the limits against the
    inputs, the model name (model provider, section 4) and the access
    identifier of the repository against the one of the work order (section 2).
    """
    if not isinstance(order, dict):
        return "the work order is not a mapping of fields"
    limits = order.get("limits")
    checks = (
        (order.get("schema") == "factory/workorder/1", "its schema is not factory/workorder/1"),
        (order.get("by") == "factory", "it is not written by the factory"),
        (isinstance(order.get("id"), str) and WORK_ORDER_ID.fullmatch(order["id"]), "its identifier has another form"),
        (order.get("run") == inputs["run_id"], "it names another run"),
        (isinstance(order.get("task"), str) and TASK.fullmatch(order["task"]), "its task has another form"),
        (isinstance(order.get("base_commit"), str) and COMMIT.fullmatch(order["base_commit"]), "its base commit is not a full commit identifier"),
        (isinstance(order.get("instruction"), str) and order["instruction"].strip(), "it has no instruction"),
        (isinstance(order.get("allowed_paths"), list) and order["allowed_paths"] and all(safe_path(p) for p in order["allowed_paths"]),
         "its allowed paths are missing or not relative paths inside the repository"),
        (isinstance(limits, dict) and all(type(limits.get(k)) is int and limits[k] >= 1 for k in ("time_minutes", "turns")),
         "its limits are missing or not whole numbers"),
        (order.get("adapter") == "claude-code", "it is not a work order for the adapter claude-code"),
        (isinstance(order.get("model_requested"), str) and MODEL.fullmatch(order["model_requested"]),
         "its model name does not have the form the factory accepts"),
        (isinstance(order.get("credential"), str) and CREDENTIAL.fullmatch(order["credential"]),
         "it names no access identifier"),
    )
    for holds, problem in checks:
        if not holds:
            return f"the work order of {inputs['run_id']} cannot be run: {problem}"
    if limits["turns"] != inputs["turns"] or limits["time_minutes"] != inputs["agent_minutes"]:
        return "the inputs turns and agent_minutes are not the limits of the work order"
    if not credential:
        return "the repository has no variable FACTORY_CREDENTIAL_ID; the access of the run cannot be named"
    if credential != order["credential"]:
        return ("the access identifier of the repository is not the one of the work order: "
                "the access was replaced after the run was dispatched")
    return None


GOOD_SIGNATURE = re.compile(r'^Good "git" signature for (\S+) with \S+ key \S+\s*$', re.MULTILINE)


def signed_order(records: Path, path: str, signers: Path) -> Any:
    """The work order as the commit that added it holds it, if that commit is signed with the recording key.

    The work order tells the job what to run and with which access, and it
    comes from a branch that the job only reads. So the job takes it only
    from a commit that carries a good signature of a key of the role
    `factory` on the list of signers of the default branch, which is the
    trusted checkout of the job. A file that a later commit changed is not
    read: the content comes from the signed commit itself.
    """
    def git(*args: str) -> subprocess.CompletedProcess:
        return subprocess.run(["git", "-C", str(records), *args], env=dict(os.environ, LC_ALL="C", TZ="UTC"),
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    listed = git("log", "--diff-filter=A", "--format=%H", "HEAD", "--", path)
    commits = listed.stdout.decode("ascii", errors="replace").split()
    if listed.returncode != 0 or len(commits) != 1:
        raise Refused(f"the commit of the records branch that added {path} cannot be found; "
                      "the records branch must be checked out with its whole history")
    if not signers.is_file():
        raise Refused("the list of signers of the default branch cannot be read")
    verified = git("-c", "gpg.format=ssh", "-c", f"gpg.ssh.allowedSignersFile={signers.resolve()}",
                   "-c", "gpg.minTrustLevel=fully", "verify-commit", commits[0])
    match = GOOD_SIGNATURE.search((verified.stderr + b"\n" + verified.stdout).decode("utf-8", errors="replace"))
    if verified.returncode != 0 or not match:
        raise Refused(f"the commit {commits[0]} that added {path} has no good signature of a key on the list of "
                      "signers of the default branch")
    if not (match.group(1).endswith("@role-factory") and len(match.group(1)) > len("@role-factory")):
        raise Refused(f"the commit {commits[0]} that added {path} is signed by {match.group(1)}, "
                      "not with the recording key of the factory")
    shown = git("show", f"{commits[0]}:{path}")
    try:
        return yaml.safe_load(shown.stdout.decode("utf-8")) if shown.returncode == 0 else None
    except (UnicodeDecodeError, yaml.YAMLError):
        return None


def find_order(records: Path, run_id: str, signers: Path) -> Any:
    """The one work order of the records branch that names this run, from the signed commit that added it."""
    found = []
    for file in sorted((records / "workorders").glob("*.yaml")):
        try:
            data = yaml.safe_load(file.read_bytes().decode("utf-8"))
        except (OSError, UnicodeDecodeError, yaml.YAMLError):
            continue
        if isinstance(data, dict) and data.get("run") == run_id:
            found.append((data, file))
    if len(found) != 1:
        raise Refused(f"the records branch holds {len(found)} work orders for {run_id}, not one")
    data, file = found[0]
    signed = signed_order(records, file.relative_to(records).as_posix(), signers)
    if signed != data:
        raise Refused(f"{file.name} of the records branch is not what its signed commit holds")
    return signed


def order(args) -> int:
    work = Path(args.work)
    try:
        inputs = checked_inputs()
        found = find_order(Path(args.records), inputs["run_id"], Path(args.signers))
        problem = order_problem(found, inputs, env("CREDENTIAL_ID"))
        if problem:
            raise Refused(problem)
    except Refused as exc:
        work.mkdir(parents=True, exist_ok=True)
        (work / "start-failed.txt").write_bytes(str(exc).encode("utf-8"))
        raise
    write_json(work / "order.json", found)
    (work / "instruction.txt").write_bytes(found["instruction"].encode("utf-8"))
    output("base_commit", found["base_commit"])
    output("model", found["model_requested"])
    print(f"work order {found['id']} read: task {found['task']}, access {found['credential']}, model {found['model_requested']}")
    return 0


# --------------------------------------------------------------------- package

def numbers_only(value: Any, depth: int = 0) -> Any:
    """A copy that keeps numbers, true, false and null under their names, and drops every text."""
    if isinstance(value, bool) or value is None or isinstance(value, (int, float)):
        return value
    if isinstance(value, dict) and depth < 4:
        kept = {}
        for key, item in value.items():
            if isinstance(key, str) and MODEL_KEY.fullmatch(key):
                copied = numbers_only(item, depth + 1)
                if copied is not None or item is None:
                    kept[key] = copied
        return kept
    return None


def summary_of(result: Any) -> dict[str, Any] | None:
    """What the report keeps of the result of the agent, or None if the result is not a mapping.

    Numbers and identifiers are copied under the names the agent gave them.
    The answer of the model is dropped. Of an error, the first
    ERROR_TEXT_LIMIT characters of its text are kept.
    """
    if not isinstance(result, dict):
        return None
    kept: dict[str, Any] = {}
    for name in RESULT_VALUES:
        value = result.get(name)
        if isinstance(value, (bool, int, float)) or (isinstance(value, str) and len(value) <= 100):
            kept[name] = value
    for name in RESULT_COUNTS:
        if isinstance(result.get(name), dict):
            kept[name] = numbers_only(result[name])
    denials = result.get("permission_denials")
    if isinstance(denials, list):
        kept["permission_denials"] = [d["tool_name"] for d in denials if isinstance(d, dict)
                                      and isinstance(d.get("tool_name"), str) and TOOL_NAME.fullmatch(d["tool_name"])]
    if result.get("is_error") is True or result.get("subtype") != "success":
        text = result.get("result")
        if not isinstance(text, str):
            errors = result.get("errors")
            text = "; ".join(e for e in errors if isinstance(e, str)) if isinstance(errors, list) else ""
        kept["error_text"] = " ".join(text.split())[:ERROR_TEXT_LIMIT]
    return kept


def agent_state(work: Path) -> dict[str, Any]:
    """What is known of the step that ran the agent: whether it began, its exit code, the result it wrote."""
    exit_text = (work / "agent-exit").read_text(encoding="utf-8").strip() if (work / "agent-exit").is_file() else ""
    result_file = work / "result.json"
    written = result_file.is_file() and result_file.stat().st_size > 0
    result = read_json(result_file) if written else None
    return {"began": (work / "agent-began").is_file(),
            "exit_code": int(exit_text) if re.fullmatch(r"\d{1,3}", exit_text) else None,
            "result": summary_of(result),
            "result_readable": (isinstance(result, dict) if written else None)}


def git(git_dir: Path, project: Path, *args: str, stdin: bytes | None = None) -> subprocess.CompletedProcess:
    """Git on the checked-out project, with the Git folder that was kept away from the agent.

    No hook, no file monitor and no configuration of the user take part, and a
    path is always read as the path it is, never as a pattern.
    """
    environment = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    environment.update(GIT_DIR=str(git_dir), GIT_WORK_TREE=str(project), GIT_LITERAL_PATHSPECS="1",
                       GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", LC_ALL="C")
    return subprocess.run(["git", "-c", "core.hooksPath=" + os.devnull, "-c", "core.fsmonitor=false",
                           "-c", "core.autocrlf=false", "-c", "core.quotePath=false", *args],
                          cwd=project, env=environment, input=stdin, stdin=None if stdin is not None else subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def scan(gitleaks: str, patch: bytes) -> str | None:
    """`secret` if the scanner found something, `failed` if it could not decide, None if it found nothing."""
    with tempfile.TemporaryDirectory(prefix="agent-scan-") as empty:
        environment = {k: v for k, v in os.environ.items() if not k.startswith("GITLEAKS_")}
        try:
            done = subprocess.run([gitleaks, "stdin", "--no-banner", "--redact"], input=patch, cwd=empty, env=environment,
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)
        except (OSError, subprocess.TimeoutExpired):
            return "failed"
    return None if done.returncode == 0 else "secret" if done.returncode == 1 else "failed"


def make_package(project: Path, git_dir: Path, order_data: dict[str, Any], state: dict[str, Any], gitleaks: str,
                 out: Path) -> dict[str, Any]:
    """Make `change.patch` and `manifest.json` under `out` (adapter contract, 4.2, step 5). Returns what happened."""
    def none(reason: str, secret: bool = False) -> dict[str, Any]:
        return {"made": False, "reason": reason, "secret_found": secret}

    result = state["result"] or {}
    if state["exit_code"] != 0 or result.get("subtype") != "success" or result.get("is_error") is True:
        return none("the agent did not end with success")
    base = order_data["base_commit"]
    for path in order_data["allowed_paths"]:
        # A path of the allowlist that exists nowhere is not an error: the agent need not touch every one.
        there = (project / path).exists() or git(git_dir, project, "ls-files", "--", path).stdout.strip()
        if there and git(git_dir, project, "add", "--all", "--", path).returncode != 0:
            return none(f"the changes under {path} could not be staged")
    diff = git(git_dir, project, "diff", "--cached", "--binary", "--no-color", "--no-ext-diff", "--no-textconv", base)
    names = git(git_dir, project, "diff", "--cached", "--name-only", "--no-renames", "-z", base)
    if diff.returncode != 0 or names.returncode != 0:
        return none("the changes could not be compared with the base commit")
    patch = diff.stdout
    files = sorted(name for name in names.stdout.decode("utf-8", errors="replace").split("\0") if name)
    if not patch or not files:
        return none("the agent changed nothing inside the allowed paths")
    if len(patch) > MAX_PATCH_BYTES:
        return none(f"the patch has {len(patch)} bytes; the limit is {MAX_PATCH_BYTES}")
    found = scan(gitleaks, patch)
    if found == "secret":
        return none("the secret scanner found a possible secret in the changes", secret=True)
    if found is not None:
        return none("the secret scanner could not be run; no package without a scan")
    digest = hashlib.sha256(patch).hexdigest()
    out.mkdir(parents=True, exist_ok=True)
    (out / "change.patch").write_bytes(patch)
    write_json(out / "manifest.json", {"run_id": order_data["run"], "base_commit": base, "sha256": digest,
                                       "size": len(patch), "files": files})
    return {"made": True, "reason": None, "secret_found": False, "sha256": digest, "files": len(files)}


def package(args) -> int:
    work = Path(args.work)
    order_data = read_json(work / "order.json")
    if not isinstance(order_data, dict):
        raise Refused("the work order of this job is missing")
    made = make_package(Path(args.project).resolve(), Path(args.git_dir).resolve(), order_data, agent_state(work),
                        args.gitleaks, Path(args.out))
    write_json(work / "package-state.json", made)
    output("made", "true" if made["made"] else "false")
    print("package made" if made["made"] else f"no package: {made['reason']}")
    return 0


# ---------------------------------------------------------------------- report

def build_report(work: Path) -> dict[str, Any]:
    """`agent-report.json` from what the steps left in the work folder (adapter contract, 4.2, step 6)."""
    state = agent_state(work)
    version_file, failed_file = work / "agent-version", work / "start-failed.txt"
    version = version_file.read_text(encoding="utf-8", errors="replace").strip()[:100] if version_file.is_file() else None
    start_failed = failed_file.read_text(encoding="utf-8", errors="replace").strip()[:ERROR_TEXT_LIMIT] if failed_file.is_file() else None
    made = read_json(work / "package-state.json")
    credential = env("CREDENTIAL_ID")
    return {
        "schema": REPORT_SCHEMA,
        "run_id": env("RUN_ID"),
        "platform_run": platform_run(),
        "duplicate": False,
        # the variable of the repository as this job saw it; not a secret, and not proof of which token was used
        "credential": credential if CREDENTIAL.fullmatch(credential) else None,
        "start_failed": start_failed,
        "steps": {"order": env("ORDER_OUTCOME") or None, "agent": env("AGENT_OUTCOME") or None},
        "agent": {"began": state["began"], "exit_code": state["exit_code"], "version": version or None},
        "result": state["result"],
        "result_readable": state["result_readable"],
        "package": made if isinstance(made, dict) else {"made": False, "reason": "the step that makes the package did not run",
                                                         "secret_found": False},
    }


def report(args) -> int:
    made = build_report(Path(args.work))
    write_json(Path(args.out) / "agent-report.json", made)
    # Only the summary is printed, never the result (model provider, section 5).
    result = made["result"] or {}
    print(f"report written: agent step {made['steps']['agent']}, exit code {made['agent']['exit_code']}, "
          f"result {result.get('subtype', 'none')}, turns {result.get('num_turns', 'not reported')}, "
          f"package {'made' if made['package']['made'] else 'none'}")
    return 0


# ------------------------------------------------------------------------ main

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Steps of the agent job of the AI Software Factory.")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("look")
    sub = commands.add_parser("duplicate")
    sub.add_argument("--out", required=True)
    sub = commands.add_parser("order")
    sub.add_argument("--records", required=True)
    sub.add_argument("--signers", required=True)
    sub.add_argument("--work", required=True)
    sub = commands.add_parser("package")
    for name in ("--project", "--git-dir", "--work", "--gitleaks", "--out"):
        sub.add_argument(name, required=True)
    sub = commands.add_parser("report")
    sub.add_argument("--work", required=True)
    sub.add_argument("--out", required=True)
    args = parser.parse_args(argv)
    try:
        return {"look": look, "duplicate": duplicate, "order": order, "package": package, "report": report}[args.command](args)
    except Refused as exc:
        print(f"::error::{exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
