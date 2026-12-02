import Mathlib

theorem odd_plus_odd (a b : ℕ) :
    ∃ k : ℕ, (2 * a + 1) + (2 * b + 1) = 2 * k := by
  refine ⟨a + b + 1, ?_⟩
  omega

#print axioms odd_plus_odd
