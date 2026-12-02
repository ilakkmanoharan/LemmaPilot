import Mathlib

theorem nat_square_mod_four (n : ℕ) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  simp only [Nat.mul_mod n n 4]
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize n % 4 = r at hr ⊢
  interval_cases r <;> decide

#print axioms nat_square_mod_four
