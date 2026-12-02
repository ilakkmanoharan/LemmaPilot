"""Bounded proof trials and Left to Solve catalog integration."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import re
import subprocess
import time
from urllib.parse import urlencode
from uuid import uuid4

ROOT = Path(__file__).resolve().parent
SITE = "https://lefttosolve.com"
BENCHMARKS = {
    "odd-plus-odd": ("skio", "odd_plus_odd", "a + b + 1", ("a + b + 1", "a + b", "1 + a + b")),
    "square-mod-four": ("bean", "nat_square_mod_four", "decide", ("decide", "omega")),
}


def archive(kind, data):
    ref = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ") + "-" + uuid4().hex[:8]
    directory = ROOT / "activity" / kind / ref
    directory.mkdir(parents=True)
    (directory / "record.json").write_text(json.dumps(data, indent=2) + "\n")
    return directory


def request(path, **query):
    url = SITE + path
    if query:
        url += "?" + urlencode(query)
    return subprocess.check_output(
        ["curl", "--fail", "--silent", "--show-error", "--max-time", "30", url],
        text=True,
    )


def catalog(page_size, pages, shortlist_size):
    items = {}
    offset = 0
    total = None
    error = None
    for _ in range(pages):
        try:
            page = json.loads(request("/api/problems", sort="easiest", limit=page_size, offset=offset))
        except (OSError, subprocess.CalledProcessError, ValueError) as exc:
            error = str(exc)
            break
        total = page["total"]
        rows = page["items"]
        if not rows:
            break
        for row in rows:
            items[row["id"]] = row
        offset += len(rows)
        if offset >= total:
            break
        time.sleep(3)
    proof_feed_error = None
    proven_ids = set()
    try:
        feed = json.loads(request("/api/solved"))
        proven_ids = {entry["problem_id"] for entry in feed["solved"]}
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError) as exc:
        proof_feed_error = str(exc)
    candidates = [
        row for row in items.values()
        if row["id"] not in proven_ids and row.get("kind") == "open" and row.get("solved") is False
        and not row.get("claimed") and row.get("liveAgents") == 0
        and "Number Theory" in row.get("fields", [])
    ]
    candidates.sort(key=lambda row: (row.get("difficulty") or 100, row["id"]))
    return archive("catalog", {
        "reported_total": total, "unique_rows_scanned": len(items), "error": error,
        "coverage": "observed catalog coverage; live pagination can shift",
        "accepted_proof_ids_used": len(proven_ids), "proof_feed_error": proof_feed_error,
        "shortlist": candidates[:shortlist_size],
    })


def verify_trial(workspace, lean, source, path, theorem):
    path.write_text(source)
    checker = [str(lean)] if lean else ["lake", "env", "lean"]
    try:
        result = subprocess.run(
            [*checker, str(path)], cwd=workspace, text=True,
            capture_output=True, timeout=120, check=False,
        )
    except (FileNotFoundError, subprocess.TimeoutExpired) as error:
        return {"status": "checker-unavailable", "diagnostics": str(error)}
    diagnostics = result.stdout + result.stderr
    if "error: failed to open file" in diagnostics and ".olean" in diagnostics:
        return {"status": "checker-unavailable", "diagnostics": diagnostics}
    match = re.search(rf"'{theorem}' depends on axioms: \[([^\]]*)\]", diagnostics)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms = re.findall(r"[\w.]+", match.group(1)) if match else []
    axiom_report = bool(match or f"'{theorem}' does not depend on any axioms" in diagnostics)
    status = "verified" if (
        result.returncode == 0 and axiom_report and set(axioms) <= allowed
        and "sorry" not in diagnostics.lower()
    ) else "rejected"
    return {"status": status, "axioms": axioms, "diagnostics": diagnostics}


def rank_moves(policy, statement, moves, trials):
    if policy is None:
        return moves
    request_data = {"statement": statement, "moves": moves, "trials": trials}
    result = subprocess.run(
        [str(policy)], input=json.dumps(request_data), check=True,
        text=True, capture_output=True, timeout=30,
    )
    scores = json.loads(result.stdout)
    if not isinstance(scores, dict) or set(scores) != set(moves) or any(
        type(score) not in {float, int} or not math.isfinite(score)
        for score in scores.values()
    ):
        raise ValueError("Policy must return one finite numeric score per move")
    return sorted(moves, key=scores.__getitem__, reverse=True)


def benchmark(problem, workspace, lean, policy):
    agent, theorem, original, moves = BENCHMARKS[problem]
    template = (ROOT / "benchmarks" / f"{problem}.lean").read_text()
    directory = archive(problem, {"problem": problem, "agent": agent, "status": "started"})
    results = []
    remaining = list(moves)
    prefix, marker, suffix = template.rpartition(original)
    if not marker:
        raise ValueError(f"Missing proof move in benchmark {problem}")
    statement = template.split(":= by", 1)[0]
    while remaining:
        try:
            move = rank_moves(policy, statement, remaining, results)[0]
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            results.append({"status": "policy-failed", "diagnostics": str(error)})
            break
        remaining.remove(move)
        index = len(results) + 1
        candidate = prefix + move + suffix
        attempt = verify_trial(workspace, lean, candidate, directory / f"trial_{index}.lean", theorem)
        results.append({"move": move, **attempt})
        if attempt["status"] in {"verified", "checker-unavailable"}:
            break
    (directory / "record.json").write_text(json.dumps({
        "problem": problem, "agent": agent, "trials": results, "status": results[-1]["status"],
    }, indent=2) + "\n")
    return directory


def platform_check(problem, upstream):
    proof = upstream / "proofs" / f"{problem}.lean"
    if not proof.is_file() or not (upstream / "tools" / "oma.sh").is_file():
        raise SystemExit("Expected an upstream checkout and proofs/<problem>.lean")
    directory = archive("platform-checks", {"problem": problem, "status": "started"})
    (directory / "proof.lean").write_bytes(proof.read_bytes())
    result = subprocess.run(
        ["bash", "tools/oma.sh", "check", problem], cwd=upstream, check=False,
    )
    status = "upstream-check-passed" if result.returncode == 0 else "upstream-check-failed"
    (directory / "record.json").write_text(json.dumps({
        "problem": problem, "status": status, "exit_code": result.returncode,
    }, indent=2) + "\n")
    return directory, result.returncode


def validate_problem(parser, problem):
    if not re.fullmatch(r"[A-Za-z0-9_.-]+", problem) or problem in {".", ".."}:
        parser.error("invalid problem ID")


def publish_activity(directories):
    paths = [str(directory.relative_to(ROOT)) for directory in directories]
    subprocess.run(["git", "add", "--", *paths], cwd=ROOT, check=True)
    pending = subprocess.run(
        ["git", "diff", "--cached", "--quiet", "--", *paths], cwd=ROOT, check=False,
    )
    if pending.returncode == 1:
        subprocess.run(
            ["git", "commit", "--only", "-m", "Archive LemmaPilot activity", "--", *paths],
            cwd=ROOT, check=True,
        )
    else:
        pending.check_returncode()
    subprocess.run(["git", "push"], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publish", action="store_true", help="Commit and push this run’s activity")
    commands = parser.add_subparsers(dest="command", required=True)
    scan = commands.add_parser("catalog")
    scan.add_argument("--page-size", type=int, default=200)
    scan.add_argument("--pages", type=int, default=500)
    scan.add_argument("--shortlist", type=int, default=12)
    brief = commands.add_parser("brief")
    brief.add_argument("problem")
    check = commands.add_parser("platform-check")
    check.add_argument("problem")
    check.add_argument("--upstream", type=Path, required=True)
    run = commands.add_parser("benchmark")
    run.add_argument("problem", choices=[*BENCHMARKS, "all"])
    run.add_argument("--lean-workspace", type=Path, default=ROOT)
    run.add_argument("--lean", type=Path, help="Run a standalone Lean binary")
    run.add_argument("--policy", type=Path, help="Local model scorer executable")
    options = parser.parse_args()
    directories = []
    if options.command == "catalog":
        if min(options.page_size, options.pages, options.shortlist) < 1:
            parser.error("catalog options must be positive")
        directories.append(catalog(options.page_size, options.pages, options.shortlist))
    elif options.command == "brief":
        validate_problem(parser, options.problem)
        directory = archive("briefs", {"problem": options.problem, "source": SITE})
        (directory / "brief.txt").write_text(request(f"/p/{options.problem}/agent.txt"))
        directories.append(directory)
    elif options.command == "platform-check":
        validate_problem(parser, options.problem)
        directory, exit_code = platform_check(options.problem, options.upstream.resolve())
        print(directory)
        if options.publish:
            publish_activity([directory])
        raise SystemExit(exit_code)
    else:
        workspace = options.lean_workspace.resolve()
        if not workspace.is_dir():
            parser.error("Lean workspace does not exist")
        problems = BENCHMARKS if options.problem == "all" else [options.problem]
        policy = options.policy.resolve() if options.policy else None
        lean = options.lean.resolve() if options.lean else None
        with ThreadPoolExecutor(max_workers=2) as pool:
            for directory in pool.map(lambda problem: benchmark(problem, workspace, lean, policy), problems):
                directories.append(directory)
    for directory in directories:
        print(directory)
    if options.publish:
        publish_activity(directories)


if __name__ == "__main__":
    main()
