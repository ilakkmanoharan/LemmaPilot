def rightIndex (step : Nat) : Nat := (3 * step) / 2

theorem rightIndex_even (h : Nat) : rightIndex (2 * h) = 3 * h := by
  unfold rightIndex
  omega

theorem rightIndex_odd (h : Nat) : rightIndex (2 * h + 1) = 3 * h + 1 := by
  unfold rightIndex
  omega

theorem rightIndex_skips_two (step : Nat) : rightIndex step % 3 ≠ 2 := by
  unfold rightIndex
  omega

theorem earlier_index_has_larger_value (h : Nat) (positive : 0 < h) :
    2 * h + 1 < 2 * (3 * h - 1) := by
  omega

#print axioms rightIndex_even
#print axioms rightIndex_odd
#print axioms rightIndex_skips_two
#print axioms earlier_index_has_larger_value

/-- The record argument once the permutation's write invariants are established. -/
theorem record_from_write_invariants
    (a : Nat → Nat) (occupied : Nat → Prop)
    (bound : ∀ j, 0 < j → a j ≤ 2 * j)
    (emptyWrite : ∀ j, 0 < j → ¬ occupied j → a j = 2 * j)
    (previousEmpty : ∀ h, 0 < h → ¬ occupied (3 * h - 1))
    (occupiedWrite : ∀ m, 1 < m → occupied m →
      ∃ h, 0 < h ∧ (m = 3 * h ∨ m = 3 * h + 1) ∧ a m ≤ 2 * h + 1)
    (m : Nat) (positive : 0 < m) :
    (∀ j, 0 < j → j < m → a j < a m) ↔ (m = 1 ∨ ¬ occupied m) := by
  constructor
  · intro record
    by_cases first : m = 1
    · exact Or.inl first
    · right
      intro full
      obtain ⟨h, hp, hm, ha⟩ := occupiedWrite m (by omega) full
      have jpos : 0 < 3 * h - 1 := by omega
      have jlt : 3 * h - 1 < m := by omega
      have value := emptyWrite (3 * h - 1) jpos (previousEmpty h hp)
      have earlier := record (3 * h - 1) jpos jlt
      have bigger := earlier_index_has_larger_value h hp
      omega
  · intro reason j jpos jlt
    rcases reason with first | empty
    · omega
    · have upper := bound j jpos
      rw [emptyWrite m positive empty]
      omega

#print axioms record_from_write_invariants

/-- Transfer occupancy to a ternary class once both follow the digit recursion. -/
theorem occupancy_from_digit_recurrence
    (occupied ternaryClass : Nat → Prop)
    (occDiv : ∀ h, 0 < h → (occupied (3 * h) ↔ occupied h))
    (classDiv : ∀ h, 0 < h → (ternaryClass (3 * h) ↔ ternaryClass h))
    (occOne : ∀ h, occupied (3 * h + 1))
    (classOne : ∀ h, ternaryClass (3 * h + 1))
    (occTwo : ∀ h, ¬ occupied (3 * h + 2))
    (classTwo : ∀ h, ¬ ternaryClass (3 * h + 2)) :
    ∀ m, 0 < m → (occupied m ↔ ternaryClass m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m previous =>
    intro positive
    let h := m / 3
    have form : m = 3 * h ∨ m = 3 * h + 1 ∨ m = 3 * h + 2 := by
      dsimp [h]
      omega
    rcases form with multiple | one | two
    · have hp : 0 < h := by omega
      have hl : h < m := by omega
      rw [multiple, occDiv h hp, classDiv h hp]
      exact previous h hl hp
    · rw [one]
      exact iff_of_true (occOne h) (classOne h)
    · rw [two]
      exact iff_of_false (occTwo h) (classTwo h)

#print axioms occupancy_from_digit_recurrence
