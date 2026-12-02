# Narration transcript

## Where do records occur?

A record is a value bigger than everything before it. Kimberling’s permutation starts one, four, two, three, ten, twelve. The first three records occur at positions one, two, and five. Here is how to predict every record position without computing all the earlier values.

## How the permutation fills

We start with one in position one. At step n, there are two possible destinations, left and right. Odd steps always go right. An even step goes left if its left slot is empty, and right otherwise. Every step writes its own label.

## The last chance to fill position k

A left write must come from an even step. At step two k, its left destination is k. The right destinations are strictly increasing, and any right write to k happens before step two k. So at the final possible write, an empty k receives two k. An occupied k keeps its earlier value.

## One invariant for early writes

Before step two k, a nonzero value at k greater than one must have arrived from the right. If the value is v, the destination was the floor of three v over two. This gives two facts at once. The destination cannot have remainder two modulo three. And three times the stored value lies between two k and two k plus one.

## The ternary recurrence

At position three h, the only early write can come from step two h. That even step goes right exactly when h was already occupied. At three h plus one, the odd step two h plus one goes right automatically. Position one starts occupied. Nothing writes early to three h plus two. Repeatedly dividing by three strips off trailing ternary zeros. The first nonzero digit tells us whether the slot is occupied early.

## Why this determines the records

An empty slot receives two k. Every earlier value is at most twice its index, so this is a record. If k is already occupied and exceeds one, choose the preceding position with remainder two modulo three, at most two places back. That position received twice its index. The early write bound shows it is strictly larger than the value at k.

## The result and the Lean proof

The records are position one and the positions whose lowest nonzero ternary digit is two. Dekking established the record characterization, and Genbox wrote the accepted Lean proof. LemmaPilot’s replacement combines separate inductions into one invariant. The official counter measured four thousand nine hundred sixty eight versus six thousand two hundred forty two characters, about twenty percent shorter.

## Read the paper. Inspect the proof.

The paper, Lean source, and axiom audit are in the LemmaPilot repository. The candidate passed a local core Lean check. The full upstream Mathlib verdict remains pending. Thanks for watching.
