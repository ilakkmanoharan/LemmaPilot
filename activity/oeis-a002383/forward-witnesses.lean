theorem quadratic_repunit (a : Nat) :
    a ^ 2 + a + 1 = 1 + a + a ^ 2 := by
  omega

theorem quadratic_alternating_witness (a : Nat) :
    (a ^ 2 + a + 1) * ((a + 1) + 1) = (a + 1) ^ 3 + 1 := by
  grind

theorem quadratic_base_nontrivial (a : Nat)
    (greater : 1 < a ^ 2 + a + 1) (notThree : a ^ 2 + a + 1 ≠ 3) : 1 < a := by
  by_cases base : 1 < a
  · exact base
  · have cases : a = 0 ∨ a = 1 := by omega
    rcases cases with rfl | rfl <;> simp_all

#print axioms quadratic_repunit
#print axioms quadratic_alternating_witness
#print axioms quadratic_base_nontrivial
