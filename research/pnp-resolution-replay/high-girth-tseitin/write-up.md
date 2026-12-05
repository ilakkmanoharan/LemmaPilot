# What high girth buys a Tseitin cache

A Tseitin formula places a parity constraint at every vertex. Setting an edge to true flips the required parity at its two endpoints. Two assignments to the same fixed edges leave exactly the same labelled charges when their differing edges touch each vertex an even number of times. Lean checks both directions.

Fix any k edges, with k smaller than the length of the shortest cycle. There are exactly 2^k distinct labelled charge vectors. A full cycle shows why the threshold matters: flipping its edges toggles each cycle vertex twice.

We tried this on a 32-vertex asymmetric cubic graph with girth six. Its five-edge cycle prefix gave 32 different labelled charge vectors. On the full six-edge cycle, 64 assignments gave 32 vectors. Lean checked that the all-zero and all-one histories, with six forced spoke assignments, reached the same connected CNF. The equality holds with the original variable names and clause order.

Every adaptive splitter would have to reach enough surviving components, and those components would have to retain distinct keys under renaming, for this approach to prove an all-policy lower bound. The fixed-edge result supplies an exact local count. The general cache bound and P = NP remain open.

[Read the paper on SciLayer](https://sci-layer.vercel.app/articles/high-girth-tseitin-cache)
· [Download the paper](high-girth-tseitin-cache.pdf)
· [Watch the explainer](high-girth-tseitin-explainer.mp4)
· [English captions](high-girth-tseitin-explainer.vtt)
