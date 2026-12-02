
theorem odd_plus_odd (a b : Nat) :
    ∃ k : Nat, (2 * a + 1) + (2 * b + 1) = 2 * k := by
  refine ⟨a + b, ?_⟩
  omega

#print axioms odd_plus_odd
