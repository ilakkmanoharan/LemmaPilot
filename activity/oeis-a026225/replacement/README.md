# A026225 shorter replacement

The replacement adapts Genbox's proof from upstream PR #76813 and replaces three separate inductions with one early-write invariant. The statement remains pinned to the upstream declaration.

The upstream size tool reports 4,968 vs. 6,242 characters, a 20.4% reduction. The upstream linter accepted the candidate. The core-only harness uses the upstream definitions with an equivalent local implementation of Function.update. Lean 4.33.1 checked the full proposition and reported propext, Classical.choice, and Quot.sound. Upstream Mathlib CI is the final verification.

Sources: lefttosolve2/open-math-agents commit 9f415ee8d4650ffe3ac89b3e3015ea252f3ea0e5 and PR #76813.

Submission is blocked at the fork. GitHub returned HTTP 500 on both Git pushes and HTTP 502 on the branch-creation API call. The upstream PR query returned no matching submission, so the official CI has no PR to check.
