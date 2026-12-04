import Std

/-!
For six nonzero integer relative speeds, the required clearance is 1/7.
At grid time a/q, a speed v has circle distance min(r, q-r)/q with
r = av mod q. We classify the successful numerators for every pair sum
in a concrete example, including equal indices.
-/

namespace LonelyRunner.PairObstruction

def speed (i : Fin 6) : Nat := #[1, 4, 5, 6, 7, 11][i.val]'i.isLt

abbrev clears (a q : Nat) : Prop :=
  ∀ k : Fin 6, let r := (a * speed k) % q
               q ≤ 7 * min r (q - r)

private theorem sumPos : ∀ i j : Fin 6, 0 < speed i + speed j := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem residueTable : ∀ i j : Fin 6, ∀ b : Fin (speed i + speed j),
    clears b.val (speed i + speed j) ↔
      ((speed i = 6 ∧ speed j = 7) ∨ (speed i = 7 ∧ speed j = 6)) ∧
      (b.val = 4 ∨ b.val = 9) := by decide

/-- The pair {6,7} is the only one that works, and exactly two residues work. -/
theorem classify (i j : Fin 6) (a : Nat) :
    clears a (speed i + speed j) ↔
      ((speed i = 6 ∧ speed j = 7) ∨ (speed i = 7 ∧ speed j = 6)) ∧
      (a % (speed i + speed j) = 4 ∨ a % (speed i + speed j) = 9) := by
  let q := speed i + speed j
  let b : Fin q := ⟨a % q, Nat.mod_lt _ (sumPos i j)⟩
  simpa only [b, q, clears, Nat.mod_mul_mod] using residueTable i j b

#print axioms classify

end LonelyRunner.PairObstruction
