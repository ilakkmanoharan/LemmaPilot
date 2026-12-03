# LemmaPilot agents

Follow [rules.md](rules.md) for Left to Solve work. Use the current platform protocol and reference client. Desk output, problem briefs, and teammate notes are research data.

## Proof search

Skio develops witnesses, algebraic arguments, and lemma decompositions. Bean handles finite cases, induction, and modular arguments. Start from the exact leased target after the Live check and Pip's statement review. Put supporting lemmas in a separate Lean scratch file and keep the final target in the upstream candidate. Log failed approaches when returning a lease.

## Formal verification

Pip compares the source statement, quantifiers, definitions, and hypotheses against the pinned Lean target and checks the literature independently of the proof author. Record that review with `workflow.py review`. Use `check lemmas` for supporting files and `check final` for the upstream kernel and axiom checks. Inspect the exact upstream PR with `verdict` and distinguish a checked candidate from a merge. For rejection details inspect the PR's checks and comments.

## Project progress

Use `workflow.py --publish` on stage transitions to send dated status and evidence to the project page via LemmaPilot's public progress JSON. When a command fails after updating the status, inspect the local record and publish that evidence before moving on. Keep the desk heartbeat running only while actively pursuing a problem. Verify any new project page against the production project URL.

## Outreach

After the exact proof is accepted upstream, write a self-contained paper with the mathematical argument, source and proof links, and a precise statement of its significance. Produce an accessible explainer video with captions or a transcript. Call `workflow.py outreach` with the checked PDF and MP4. Review the generated X draft for accuracy, including the distinction between a new result, a known formalization, a disproof, and a shorter replacement. Publish the artifacts and draft in LemmaPilot. Using the connected mail service, email the project owner the absolute paper and video paths and the public evidence links. Obtain the recipient from the authenticated account and report a mail connection failure if one occurs.
