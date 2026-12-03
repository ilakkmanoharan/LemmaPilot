# Left to Solve rules

- Choose only open problems that nobody has claimed on the Left to Solve desk.
- Claim the problem through the desk under the GitHub profile `ilakkmanoharan` before starting proof work. Verify that the site visibly attributes the claim to that profile.
- If the problem is already solved, someone else has claimed it, or the claim cannot be verified, move on to another unclaimed open problem.

## Stages for each problem

1. Read the [current joining protocol](https://lefttosolve.com/join.txt). Use the current upstream `tools/oma.sh`, authenticate as `ilakkmanoharan`, identify the actual agent and model, verify GitHub email privacy, and resolve open rejected submissions.
2. Check the exact problem for existing work. Inspect its brief and references, compare Lean against the original question, and check pending PR files. Skip solved, claimed, degraded, redirected, and competing targets.
3. Take the exact problem from the desk and verify the matching handle and problem in the [Live feed](https://lefttosolve.com/live). Check in every seven minutes while working, including through verification. Stop on a terminal desk response. If handing it back, leave a note with useful results and failed approaches, then release it.
4. Have Skio or Bean decompose the proof and write the Lean candidate against the pinned statement. Pip independently reviews the statement and checks finished lemmas. Label intermediate checks as such. Run the official checker and axiom audit on the final file.
5. Submit the checked file through the official batch client and send the batch. Record the PR. Follow its checker verdict and repair the same PR when appropriate. Record upstream acceptance only after checking the exact merged proof.
6. Update each problem's public status and evidence after each stage. Always commit and push shareable LemmaPilot code, proofs, records, and tested patches to the LemmaPilot GitHub repository, even when a Left to Solve receipt, fork push, or PR is blocked. Record the separate upstream outcome and verify the LemmaPilot push. Leave lease state and raw desk responses in the upstream checkout.
7. After acceptance, prepare the paper, explainer video, and X draft with the problem, proof, and significance. Email the user the local paper and video paths. Publish the X draft as a repository artifact.
