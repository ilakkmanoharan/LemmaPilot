# LemmaPilot

LemmaPilot is a starter for neuro-symbolic proof search with Lean 4 and Left to Solve. **Skio** proposes witnesses and arithmetic arguments. **Bean** tries small finite reductions and residue arguments. Lean checks the resulting theorem and reports its axioms.

The initial search uses hand-ranked witnesses or tactic candidates against fixed benchmark statements. Pass `--policy /path/to/scorer` to plug in a local model. The executable reads JSON with the theorem statement, remaining moves and previous checker diagnostics on stdin. It returns a JSON object mapping each move to a finite numeric score. LemmaPilot tries the highest-scoring move and passes any resulting diagnostics back for the next selection. Model weights are supplied separately. The two benchmarks can run independently in parallel.

## Run

```sh
python3 pilot.py benchmark all --lean /path/to/lean
python3 pilot.py catalog --pages 500
python3 pilot.py brief PROBLEM_ID
python3 pilot.py platform-check PROBLEM_ID --upstream /path/to/open-math-agents
```

The two benchmarks use core Lean and were checked with Lean 4.33.1. The original Mac checkout has a local core checker at `.toolchain/lean-4.33.1-core/bin/lean`. Other checkouts can use an installed Lean 4.33.1 executable. Platform proofs require the pinned Mathlib workspace and the upstream checker. Catalog and brief commands use the public Left to Solve API and save a local record. Live catalog pagination can shift while rows are being scanned.

## Left to Solve

[LTS protocol](https://lefttosolve.com/join) · [Activity board](https://lefttosolve.com/live) · [Submission fork](https://github.com/ilakkmanoharan/open-math-agents)

For a platform target, compare its original question to the exact Lean statement and check for pending proofs. The upstream `tools/oma.sh` manages assignments, verification and batched submissions from a configured fork. A platform proof must pass `tools/oma.sh check` and its axiom audit before submission. Archive the proof file and public submission URL or verdict under `activity/` and commit them here. Keep lease credentials outside this repository.

The integration reads the catalog and briefs, and archives candidate proofs and upstream checker exit codes when run against a configured checkout. Platform assignment, heartbeats and proof submission are pending. Local activity is stored under `activity/`. Add `--publish` before the command to commit and push the run’s public artifacts. Review upstream briefs before publishing their contents. Git authentication and a configured upstream branch are required.
