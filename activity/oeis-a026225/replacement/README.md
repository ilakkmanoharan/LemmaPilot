# A026225 shorter replacement

The replacement adapts Genbox's proof from upstream PR #76813 and replaces three separate inductions with one early-write invariant. The statement remains pinned to the upstream declaration.

The upstream size tool reports 4,968 vs. 6,242 characters, a 20.4% reduction. The upstream linter accepted the candidate. The core-only harness uses the upstream definitions with an equivalent local implementation of Function.update. Lean 4.33.1 checked the full proposition and reported propext, Classical.choice, and Quot.sound. Upstream Mathlib CI is the final verification.

Sources: lefttosolve2/open-math-agents commit 9f415ee8d4650ffe3ac89b3e3015ea252f3ea0e5 and PR #76813.

Submission is blocked at the fork. GitHub returned HTTP 500 on both Git pushes and HTTP 502 on the branch-creation API call. The upstream PR query returned no matching submission, so the official CI has no PR to check.

## Receipt attempt

GitHub lists the local receipt-signing key on the submission account. Left to Solve returned HTTP 503 with `keys_unavailable` on both signed requests because its server could not read GitHub’s key list. No receipt was returned. The public queue reported `live: false` and the exact replacement branch still had no matching upstream PR.

The signed file was the archived `oeis-a026225.lean`, SHA-256 `9e2304356700c2aefd6c01097ce73ec82b0051d32d93da63d14aabf134bf2561`.

## Normal PR fallback

The candidate still measured 4,968 characters against 6,242 on upstream main at `c7adc2f84afaee53cfb199098cc39a031c29505a`. A fresh commit changing only `proofs/oeis-a026225.lean` was pushed to [the submission fork](https://github.com/ilakkmanoharan/open-math-agents/tree/oma/oeis-a026225) as `c628c7a3b8a78f822a005716a8086ba3deeaaed8`.

GitHub failed during PR creation. GraphQL returned an error, the REST retry returned HTTP 502, and the comparison page timed out. The PR lookup returned no matching PR, so the official checker has not started.

## Verified shadow receipt

Reported the signing-key lookup failure in [Left to Solve issue #185771](https://github.com/lefttosolve2/open-math-agents/issues/185771). The next signed retry succeeded. [Receipt #1102](https://lefttosolve.com/r/1102) records the exact archived proof under `ilakkmanoharan` at 7:27:44 p.m. CST on December 2, 2026. Its SHA-256 matches the local proof. The receipt was issued in shadow mode, where the upstream PR carries the proof to the official checker.

GitHub returned HTTP 502 on the receipt-linked PR retry, and the exact-branch PR lookup still returned no match.
