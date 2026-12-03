"""Run the staged Left to Solve workflow with the official desk client."""

import argparse
from datetime import datetime, timezone
from hashlib import sha1, sha256
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from urllib.parse import quote

from pilot import ROOT, SITE, publish_activity, request, validate_problem, verify_trial

OWNER = "ilakkmanoharan"
UPSTREAM = "lefttosolve2/open-math-agents"
PR_PREFIX = f"https://github.com/{UPSTREAM}/pull/"
PROGRESS = ROOT / "activity" / "progress.json"


class LiveFeed(HTMLParser):
    """Match the contributor and problem links in the same claim event."""

    def __init__(self, problem):
        super().__init__()
        self.problem = f"/p/{quote(problem, safe='')}"
        self.links = None
        self.text = []
        self.found = False

    def handle_starttag(self, tag, attrs):
        if tag == "li":
            self.links, self.text = set(), []
        if tag == "a" and self.links is not None:
            self.links.add(dict(attrs).get("href"))

    def handle_data(self, data):
        if self.links is not None:
            self.text.append(data)

    def handle_endtag(self, tag):
        if tag == "li" and self.links is not None:
            if {f"/a/{OWNER}", self.problem} <= self.links and re.search(
                r"\btook\b", "".join(self.text)
            ):
                self.found = True
            self.links = None


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True).strip()


def update(problem, stage, **fields):
    data = json.loads(PROGRESS.read_text()) if PROGRESS.exists() else {}
    entry = data.setdefault(problem, {})
    entry.update(fields)
    entry.setdefault("history", []).append({
        "stage": stage, "at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
    })
    temporary = PROGRESS.with_suffix(".tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    temporary.replace(PROGRESS)
    return entry


def competing_pr(problem):
    result = json.loads(gh(
        "api", "--method", "GET", "search/issues",
        "-f", f'q=repo:{UPSTREAM} is:pr is:open base:main in:title "{problem}"',
        "-F", "advanced_search=true", "-F", "per_page=20",
    ))
    if result["incomplete_results"] or result["total_count"] > len(result["items"]):
        raise ValueError("GitHub proof search was inconclusive")
    for item in result["items"]:
        pr, files = read_pr(item["number"])
        if pr["state"] != "open" or pr["base"]["ref"] != "main":
            continue
        if any(file["filename"] == f"proofs/{problem}.lean" and file["status"] != "removed"
               for file in files):
            return item["html_url"]
    return None


def read_pr(number):
    pr_path = f"repos/{UPSTREAM}/pulls/{number}"
    pr = json.loads(gh("api", pr_path))
    files = []
    for offset in range(0, pr["changed_files"], 30):
        page = offset // 30 + 1
        files.extend(json.loads(gh("api", f"{pr_path}/files?per_page=30&page={page}")))
    if len(files) != pr["changed_files"]:
        raise ValueError("GitHub did not list all files in the pull request")
    return pr, files


class Desk:
    def __init__(self, upstream, problem, model):
        self.root = upstream.resolve()
        self.problem = problem
        self.state = self.root / ".oma"
        self.lease = self.state / "leases" / problem
        self.proof = self.root / "proofs" / f"{problem}.lean"
        self.env = {**os.environ, "OMA_SITE": SITE, "OMA_AGENT": "codex",
                    "OMA_MODEL": model, "OMA_BATCH": "1", "OMA_CHECK": "tools/check.sh"}
        if not (self.root / "tools/oma.sh").is_file():
            raise ValueError("Use a current, configured open-math-agents checkout")

    def oma(self, command, *args):
        result = subprocess.run(
            ["bash", "tools/oma.sh", command, *args], cwd=self.root,
            env=self.env, check=False, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        output = result.stdout
        if self.lease.is_file():
            token = self.lease.read_text().strip()
            if token:
                output = output.replace(token, "[lease redacted]")
        print(output, end="")
        return result.returncode, output

    def require_lease(self):
        if not self.lease.is_file():
            raise ValueError("No local desk lease")
        token = self.lease.read_text().strip()
        if not token or token.startswith("offline-"):
            raise ValueError("A live desk lease is required")

    def beat(self):
        self.require_lease()
        code, output = self.oma("beat", self.problem)
        if code == 3:
            update(self.problem, "desk-stopped")
        if code or "lease expired" in output:
            raise ValueError("Desk heartbeat did not confirm an active lease")

    def claim(self):
        if any(path.is_file() for path in self.lease.parent.glob("*")):
            raise ValueError("This checkout already has a lease for the problem")
        if gh("api", "user", "--jq", ".login").lower() != OWNER:
            raise ValueError(f"GitHub must be authenticated as {OWNER}")
        opened = json.loads(gh(
            "pr", "list", "--repo", UPSTREAM, "--author", OWNER, "--state", "open",
            "--limit", "1", "--json", "number",
        ))
        if opened:
            pending = json.loads(request("/api/pending", handle=OWNER, view="open-rejections"))
            print(json.dumps(pending, indent=2))
            raise ValueError("Review open submissions and resolve any rejections before claiming")
        row = json.loads(request(f"/api/problems/{self.problem}"))
        if (row.get("kind") != "open" or row.get("solution") or row.get("solved")
                or row.get("claimed") or row.get("liveAgents") != 0):
            raise ValueError("The catalog did not confirm an open, unclaimed target")
        if competing_pr(self.problem):
            raise ValueError("An open PR already modifies the exact proof file")
        code, output = self.oma("next", "--kind", "open", "--problem", self.problem, "--exact")
        if code:
            raise ValueError("Desk refused the assignment")
        if not self.lease.exists():
            raise ValueError("The desk returned a different target; inspect the upstream lease before continuing")
        if self.lease.read_text().strip().startswith("offline-"):
            self.lease.unlink()
            raise ValueError("The desk is degraded. An offline assignment cannot appear on Live")
        self.require_lease()
        if not re.search(r"^OTHERS ON IT\s+0\s*$", output, re.M):
            self.oma("release", self.problem, "other")
            raise ValueError("The desk did not confirm an uncontested lease")
        update(self.problem, "claimed", final_sha256=None, proof_url=None,
               accepted_proof_url=None, title=row["title"], statement=row["statement"],
               problem_url=f"{SITE}/p/{self.problem}")
        self.confirm_live()

    def confirm_live(self):
        self.beat()
        for attempt in range(6):
            parser = LiveFeed(self.problem)
            try:
                parser.feed(request("/live"))
            except subprocess.CalledProcessError:
                pass
            if parser.found:
                update(self.problem, "live-confirmed", live_url=f"{SITE}/live")
                return
            if attempt < 5:
                time.sleep(10)
        raise ValueError("The matching claim has not appeared on Live. Retry 'live' before writing")

    def check_lemmas(self, source, theorem):
        self.beat()
        directory = ROOT / "activity" / self.problem / "verification" / "lemmas"
        directory.mkdir(parents=True, exist_ok=True)
        result = verify_trial(
            self.state / "formal-conjectures", None,
            source.read_text() + f"\n#print axioms {theorem}\n",
            directory / "proof.lean", theorem,
        )
        (directory / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        passed = result["status"] == "verified"
        update(self.problem, f"lemmas-{'passed' if passed else 'failed'}")
        if not passed:
            raise ValueError("Supporting lemma failed Lean or its axiom audit")

    def check(self):
        self.beat()
        verdict_path = self.state / "verdict.json"
        verdict_path.unlink(missing_ok=True)
        digest = sha256(self.proof.read_bytes()).hexdigest()
        code, _ = self.oma("check", self.problem)
        verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else {}
        passed = (code == 0 and verdict.get("verdict") == "accepted"
                  and sha256(self.proof.read_bytes()).hexdigest() == digest)
        if passed:
            directory = ROOT / "activity" / self.problem / "verification" / "final"
            directory.mkdir(parents=True, exist_ok=True)
            (directory / "proof.lean").write_bytes(self.proof.read_bytes())
        update(self.problem, f"final-{'passed' if passed else 'failed'}",
               final_sha256=digest if passed else None)
        if not passed:
            raise ValueError("The upstream checker did not accept this candidate")

    def submit(self):
        self.beat()
        state = entry(self.problem)
        if state.get("final_sha256") != sha256(self.proof.read_bytes()).hexdigest():
            raise ValueError("Check the current final proof before submission")
        code, output = self.oma("submit", self.problem)
        if code:
            raise ValueError("Upstream submit failed")
        self.finish_batch(output)

    def finish_batch(self, output=""):
        if not re.search(re.escape(PR_PREFIX) + r"[1-9][0-9]*", output):
            code, output = self.oma("send")
            if code:
                raise ValueError("Batch send failed. The upstream client retains the batch")
        sent = self.state / "batch/sent.tsv"
        path = f"proofs/{self.problem}.lean"
        snapshot = ROOT / "activity" / self.problem / "verification/final/proof.lean"
        content = snapshot.read_bytes()
        blob = sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        candidates = []
        if sent.is_file():
            for line in sent.read_text().splitlines():
                fields = line.split("\t")
                if len(fields) >= 4 and fields[2:4] == [path, blob]:
                    candidates.append(fields[1])
        candidates += re.findall(re.escape(PR_PREFIX) + r"[1-9][0-9]*", output)
        for url in reversed(dict.fromkeys(candidates)):
            if not re.fullmatch(re.escape(PR_PREFIX) + r"[1-9][0-9]*", url):
                continue
            pr, files = get_pr(url)
            if exact_pr(pr, files, self.problem, blob):
                update(self.problem, "submitted", proof_url=url)
                return
        raise ValueError("No matching PR was verified. Check the upstream batch before retrying")


def entry(problem):
    data = json.loads(PROGRESS.read_text()) if PROGRESS.exists() else {}
    return data.get(problem, {})


def get_pr(url):
    if not re.fullmatch(re.escape(PR_PREFIX) + r"[1-9][0-9]*", url):
        raise ValueError("Expected a Left to Solve pull request URL")
    return read_pr(url.removeprefix(PR_PREFIX))


def exact_pr(pr, files, problem, blob=None):
    return ((pr.get("user") or {}).get("login", "").lower() == OWNER
            and pr["base"]["ref"] == "main"
            and any(file["filename"] == f"proofs/{problem}.lean"
                    and file["status"] != "removed" and (blob is None or file["sha"] == blob)
                    for file in files))


def verdict(problem):
    url = entry(problem).get("proof_url")
    if not url:
        raise ValueError("Record an upstream submission first")
    pr, files = get_pr(url)
    if not exact_pr(pr, files, problem):
        raise ValueError("The PR does not match the owner and proof")
    if pr["merged"]:
        path = f"proofs/{problem}.lean"
        commit = pr["merge_commit_sha"]
        source = subprocess.check_output([
            "gh", "api", "-H", "Accept: application/vnd.github.raw+json",
            f"repos/{UPSTREAM}/contents/{path}?ref={commit}",
        ])
        if sha256(source).hexdigest() != entry(problem).get("final_sha256"):
            raise ValueError("Merged proof differs from the verified snapshot")
        update(problem, "upstream-accepted",
               accepted_proof_url=f"https://github.com/{UPSTREAM}/blob/{commit}/{path}")
    else:
        print(f"Upstream PR state: {pr['state']}. Review the checker comments at {url}")


def outreach(options):
    problem = options.problem
    state = entry(problem)
    proof = state.get("accepted_proof_url")
    if not proof:
        raise ValueError("Confirm upstream acceptance before publishing outreach")
    for path, suffix in ((options.paper, ".pdf"), (options.video, ".mp4")):
        if path.suffix.lower() != suffix or not path.is_file() or not path.stat().st_size:
            raise ValueError(f"Expected a nonempty {suffix} file")
    links = f"{state['problem_url']}\n{proof}"
    draft = f"{state['title']} now has a checked Lean proof. {options.significance}\n{links}\n"
    if len(draft.splitlines()[0]) + 49 > 280:
        raise ValueError("Shorten the significance sentence to fit in one X post")
    directory = ROOT / "activity" / problem / "outreach"
    directory.mkdir(parents=True, exist_ok=True)
    for source, name in ((options.paper, "paper.pdf"), (options.video, "video.mp4")):
        destination = directory / name
        if source.resolve() != destination.resolve():
            shutil.copyfile(source, destination)
    (directory / "x-draft.txt").write_text(draft)
    (directory / "README.md").write_text(
        f"# {state['title']}\n\n{options.significance}\n\n"
        f"[Problem]({state['problem_url']}) · [Lean proof]({proof})\n"
    )
    update(problem, "outreach-ready")
    print(f"Paper: {directory / 'paper.pdf'}\nVideo: {directory / 'video.mp4'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publish", action="store_true")
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--model", default=os.getenv("OMA_MODEL"))
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("claim", "live", "beat", "watch", "review", "check", "submit", "send", "verdict", "release", "outreach"):
        sub = commands.add_parser(command)
        sub.add_argument("problem")
        if command == "review":
            sub.add_argument("notes", type=Path, help="Independent exact-statement and literature review")
        if command == "check":
            sub.add_argument("stage", choices=("lemmas", "final"))
            sub.add_argument("--source", type=Path)
            sub.add_argument("--theorem")
        if command == "release":
            sub.add_argument("notes", type=Path)
            sub.add_argument("--reason", choices=("out_of_time", "too_hard", "other"), default="other")
        if command == "outreach":
            sub.add_argument("--paper", type=Path, required=True)
            sub.add_argument("--video", type=Path, required=True)
            sub.add_argument("--significance", required=True)
    args = parser.parse_args()
    problem, command = args.problem, args.command
    validate_problem(parser, problem)
    if command == "verdict":
        verdict(problem)
    elif command == "outreach":
        outreach(args)
    else:
        if not args.upstream or not args.model or not re.fullmatch(r"[\w./:+-]+", args.model):
            parser.error("desk commands require --upstream and an exact --model identifier")
        desk = Desk(args.upstream, problem, args.model)
        stages = [item["stage"] for item in entry(problem).get("history", [])]
        last_claim = max((i for i, item in enumerate(stages) if item == "claimed"), default=0)
        history = set(stages[last_claim:])
        if command in {"review", "check", "submit"} and "live-confirmed" not in history:
            parser.error("confirm the desk claim on Live first")
        if command in {"check", "submit"} and "statement-reviewed" not in history:
            parser.error("record the independent statement and literature review first")
        if command == "review":
            desk.beat()
            notes = args.notes.read_text().strip()
            if not notes:
                parser.error("review notes are empty")
            directory = ROOT / "activity" / problem
            directory.mkdir(parents=True, exist_ok=True)
            (directory / "statement-review.md").write_text(notes + "\n")
            update(problem, "statement-reviewed")
        elif command == "check":
            if args.stage == "lemmas":
                if not args.source or not args.theorem or not re.fullmatch(r"[a-zA-Z_][\w.']*", args.theorem):
                    parser.error("lemma checks require --source and a valid --theorem")
                desk.check_lemmas(args.source, args.theorem)
            else:
                desk.check()
        elif command == "watch":
            try:
                while desk.lease.exists():
                    desk.beat()
                    time.sleep(7 * 60)
            except KeyboardInterrupt:
                return
        elif command == "release":
            desk.require_lease()
            if desk.oma("note", problem, str(args.notes.resolve()))[0]:
                raise ValueError("Desk note failed")
            if desk.oma("release", problem, args.reason)[0]:
                raise ValueError("Desk release failed")
            update(problem, "released")
        elif command == "send":
            if not entry(problem).get("final_sha256"):
                parser.error("check the final proof first")
            desk.finish_batch()
        else:
            {"claim": desk.claim, "live": desk.confirm_live, "beat": desk.beat, "submit": desk.submit}[command]()
    if args.publish and PROGRESS.exists() and command != "beat":
        paths = [PROGRESS]
        directory = ROOT / "activity" / problem
        # Publish only the files created by this stage.
        artifact = {"review": directory / "statement-review.md",
                    "check": directory / "verification" / getattr(args, "stage", ""),
                    "outreach": directory / "outreach"}.get(command)
        if artifact and artifact.exists():
            paths.append(artifact)
        publish_activity(paths)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from None
