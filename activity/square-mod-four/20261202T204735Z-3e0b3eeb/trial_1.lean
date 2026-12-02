import Lean

theorem nat_square_mod_four (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod n n 4]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

#print axioms nat_square_mod_four
