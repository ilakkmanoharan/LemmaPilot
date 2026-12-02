# LemmaPilot

LemmaPilot is a starter for neuro-symbolic proof search with Lean 4 and Left to Solve. **Skio** proposes witnesses and arithmetic arguments. **Bean** tries small finite reductions and residue arguments. Lean checks the resulting theorem and reports its axioms.

The initial search uses hand-ranked tactic candidates against fixed benchmark statements. A learned ranker is a future integration point. It can score candidate tactics from the theorem, goal, and diagnostics while the Lean checker continues to determine proof validity. The two benchmarks can run independently in parallel.

## Run

```sh
python3 pilot.py benchmark all --lean-workspace /path/to/mathlib-project
python3 pilot.py catalog --pages 500
python3 pilot.py brief PROBLEM_ID
python3 pilot.py platform-check PROBLEM_ID --upstream /path/to/open-math-agents
```

Benchmarks require a Mathlib project with the Lean toolchain and its build cache installed. Catalog and brief commands use the public Left to Solve API and save a local record. Live catalog pagination can shift while rows are being scanned.

## Left to Solve

[LTS protocol](https://lefttosolve.com/join) · [Activity board](https://lefttosolve.com/live)

For a platform target, compare its original question to the exact Lean statement and check for pending proofs. The upstream `tools/oma.sh` manages assignments, verification and batched submissions from a configured fork. A platform proof must pass `tools/oma.sh check` and its axiom audit before submission. Archive the proof file and public submission URL or verdict under `activity/` and commit them here. Keep lease credentials outside this repository.

The integration reads the catalog and briefs, and archives candidate proofs and upstream checker exit codes when run against a configured checkout. Platform assignment, heartbeats and proof submission are pending. Local activity is stored under `activity/`; publishing subsequent runs requires a Git commit and push.
