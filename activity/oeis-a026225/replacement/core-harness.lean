notation "ℕ" => Nat
def Function.update (f : Nat → Nat) (k v i : Nat) := if i = k then v else f i
theorem Function.update_apply (f : Nat → Nat) (k v i : Nat) :
  Function.update f k v i = if i = k then v else f i := rfl
namespace OMA.S_oeis_a026225

/-- One step of the filling rule for `n`: write `n` at `R = n + n / 2` if `n` is odd or position
`L = n - n / 2` is already filled, otherwise write `n` at `L`. -/
def step (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  if n % 2 = 1 ∨ f (n - n / 2) ≠ 0 then Function.update f (n + n / 2) n
  else Function.update f (n - n / 2) n

/-- The partially filled sequence after `n = 2, ..., N` have been processed; `0` marks an empty
position. Initially only `a(1) = 1` is set. -/
def stage : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 1 then 1 else 0
  | N + 1 => if N + 1 < 2 then stage N else step (stage N) (N + 1)

/-- A026177 (offset 1). -/
def a (k : ℕ) : ℕ := stage (2 * k) k

/-- `k` is a term of A026179: `a j < a k` for all `1 ≤ j < k`. -/
def IsRecord (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → a j < a k

/-- `m` is a term of A026225: a number of the form `3 ^ i * (3 * k + 1)`. -/
def InA026225 (m : ℕ) : Prop := ∃ i k : ℕ, m = 3 ^ i * (3 * k + 1)

end OMA.S_oeis_a026225
open OMA.S_oeis_a026225
private theorem stage_bound (N k : ℕ) : stage N k ≤ max N 1 := by
  induction N with
  | zero => simp [stage]; split <;> simp_all
  | succ N ih =>
    simp only [stage]
    split
    · exact Nat.le_trans ih (by omega)
    · unfold step
      split <;> simp only [Function.update_apply] <;> split <;> simp_all <;> omega

private theorem a_final (k : ℕ) (hk : 1 ≤ k) :
    a k = if stage (2*k-1) k = 0 then 2*k else stage (2*k-1) k := by
  unfold a
  have hn : 2*k = (2*k-1)+1 := by omega
  conv => lhs; rw [hn]
  rw [stage]
  have hnot : ¬ (2*k-1)+1 < 2 := by omega
  simp only [hnot, ↓reduceIte]
  unfold step
  have hdiv : ((2*k-1)+1)/2 = k := by rw [← hn]; omega
  have heven : ((2*k-1)+1)%2 = 0 := by rw [← hn]; omega
  simp only [hdiv, heven, Nat.zero_ne_one, false_or]
  have hL : (2*k-1)+1-k = k := by omega
  by_cases h : stage (2*k-1) k = 0 <;> simp [h, hL, Function.update_apply] <;> omega

private theorem early_invariant (k N : ℕ) (hk : 1 < k) (hN : N < 2*k) :
    stage N k = 0 ∨ (((k % 3 ≠ 2) ∧ 2*k ≤ 3*stage N k+1) ∧ 3*stage N k ≤ 2*k+1) := by
  induction N with
  | zero => simp [stage, show k ≠ 1 by omega]
  | succ N ih =>
    simp only [stage]
    split
    · exact ih (by omega)
    · unfold step
      split <;> simp only [Function.update_apply] <;> split
      all_goals first | exact ih (by omega) | omega

private theorem residue_two_empty (k N : ℕ) (hk : k % 3 = 2) (hN : N < 2*k) :
    stage N k = 0 := by
  rcases early_invariant k N (by omega) hN with h | h
  · exact h
  · omega

private theorem a_bound (k : ℕ) (hk : 1 ≤ k) : a k ≤ 2*k := by
  have h := stage_bound (2*k) k
  unfold a
  omega

private theorem stage_gap (N k : ℕ) (hN : N+1 < 2*k) (hR : 2*k+1 < 3*(N+1)) :
    stage (N+1) k = stage N k := by
  have hd := Nat.mod_add_div (N+1) 2
  have hm := Nat.mod_lt (N+1) (by decide : 0 < 2)
  have hp : (N+1) / 2 ≤ N+1 := Nat.div_le_self _ _
  simp only [stage]
  split
  · rfl
  · unfold step
    split <;> simp only [Function.update_apply] <;> split <;> first | rfl | omega

private theorem early_from_right (k N : ℕ) (hN : N < 2*k) (hR : 2*k+1 < 3*(N+1)) :
    stage (2*k-1) k = stage N k := by
  have H : ∀ t : ℕ, t ≤ 2*k-1-N → stage (N+t) k = stage N k := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih (by omega)]
      simpa [Nat.add_assoc] using stage_gap (N+t) k (by omega) (by omega)
  have h := H (2*k-1-N) (by omega)
  have : N + (2*k-1-N) = 2*k-1 := by omega
  simpa only [this] using h

private theorem before_right (N k : ℕ) (hk : 1 < k) (h : 3*N+1 < 2*k) :
    stage N k = 0 := by
  have hb := stage_bound N k
  rcases early_invariant k N hk (by omega) with z | z
  · exact z
  · omega

private theorem early_multiple (m : ℕ) (hm : 0 < m) :
    (stage (2*(3*m)-1) (3*m) ≠ 0) ↔ stage (2*m-1) m ≠ 0 := by
  rw [early_from_right (3*m) (2*m) (by omega) (by omega)]
  have hn : 2*m = (2*m-1)+1 := by omega
  conv => lhs; rw [hn, stage]
  have hlt : ¬ (2*m-1)+1 < 2 := by omega
  simp only [hlt, ↓reduceIte]
  unfold step
  have hdiv : ((2*m-1)+1)/2 = m := by rw [← hn]; omega
  have heven : ((2*m-1)+1)%2 = 0 := by rw [← hn]; omega
  have hL : (2*m-1)+1-m = m := by omega
  have hR : (2*m-1)+1+m = 3*m := by omega
  simp only [hdiv, heven, Nat.zero_ne_one, false_or, hL, hR]
  have hzero : stage (2*m-1) (3*m) = 0 := before_right _ _ (by omega) (by omega)
  by_cases h : stage (2*m-1) m = 0 <;> simp [h, Function.update_apply, hzero] <;> omega

private theorem early_one (m : ℕ) : stage (2*(3*m+1)-1) (3*m+1) ≠ 0 := by
  by_cases hm : m = 0
  · subst m; decide
  · rw [early_from_right (3*m+1) (2*m+1) (by omega) (by omega)]
    conv => lhs; rw [stage]
    have hlt : ¬ 2*m+1 < 2 := by omega
    simp only [hlt, ↓reduceIte]
    unfold step
    have hodd : (2*m+1)%2 = 1 := by omega
    have hdiv : (2*m+1)/2 = m := by omega
    simp only [hodd, true_or, ↓reduceIte, hdiv]
    have hr : 2*m+1+m = 3*m+1 := by omega
    simp [Function.update_apply, hr]

private theorem form_three (m : ℕ) : InA026225 (3*m) ↔ InA026225 m := by
  constructor
  · rintro ⟨i, k, h⟩
    cases i with
    | zero => simp at h; omega
    | succ i =>
      refine ⟨i, k, ?_⟩
      rw [Nat.pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide) (h.trans (by ac_rfl))
  · rintro ⟨i, k, h⟩
    refine ⟨i+1, k, ?_⟩
    rw [Nat.pow_succ, h]
    ac_rfl

private theorem form_not_two (k : ℕ) (hk : k % 3 = 2) : ¬ InA026225 k := by
  rintro ⟨i, t, ht⟩
  cases i with
  | zero => simp at ht; omega
  | succ i =>
    rw [Nat.pow_succ, Nat.mul_right_comm] at ht
    have : 3 ∣ k := ⟨3^i*(3*t+1), ht.trans (Nat.mul_comm _ _)⟩
    have := Nat.mod_eq_zero_of_dvd this
    omega

private theorem early_iff (k : ℕ) (hk : 1 ≤ k) :
    (stage (2*k-1) k ≠ 0) ↔ InA026225 k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let m := k / 3
    have h : k = 3*m ∨ k = 3*m+1 ∨ k = 3*m+2 := by
      dsimp [m]
      omega
    rcases h with h | h | h
    · have hm : 0 < m := by omega
      have hl : m < k := by omega
      rw [h, early_multiple m hm, form_three]
      exact ih m hl hm
    · rw [h]
      exact iff_of_true (early_one m) ⟨0, m, by simp⟩
    · have hk2 : k % 3 = 2 := by omega
      exact iff_of_false (by simp [residue_two_empty k (2*k-1) hk2 (by omega)])
        (form_not_two k hk2)

private theorem late_value (m : ℕ) (hm : 1 ≤ m) (h : ¬ InA026225 m) : a m = 2*m := by
  have hz : stage (2*m-1) m = 0 :=
    Classical.byContradiction fun hn => h ((early_iff m hm).mp hn)
  rw [a_final m hm, hz]
  simp

private theorem early_value_bound (m : ℕ) (hm : 1 < m) (h : InA026225 m) : 3*a m ≤ 2*m+1 := by
  have he : stage (2*m-1) m ≠ 0 := (early_iff m (by omega)).mpr h
  have hb := early_invariant m (2*m-1) hm (by omega)
  rw [a_final m (by omega)]
  simp only [he, ↓reduceIte]
  exact (hb.resolve_left he).2

theorem OMA.solution : ∀ m : Nat, 1 ≤ m → (IsRecord m ↔ (m = 1 ∨ ¬ InA026225 m)) := by
  intro m hm
  constructor
  · intro hr
    by_cases h1 : m = 1
    · exact Or.inl h1
    · right
      intro hf
      have hbound := early_value_bound m (by omega) hf
      have hnot : m % 3 ≠ 2 := by intro h; exact form_not_two m h hf
      let j := if m % 3 = 0 then m-1 else m-2
      have hj1 : 1 ≤ j := by
        dsimp [j]
        have hr := Nat.mod_lt m (by decide : 0 < 3)
        split <;> omega
      have hjm : j < m := by dsimp [j]; split <;> omega
      have hjmod : j % 3 = 2 := by
        dsimp [j]
        have hr := Nat.mod_lt m (by decide : 0 < 3)
        have hd := Nat.mod_add_div m 3
        split <;> omega
      have hjlo : m ≤ j+2 := by dsimp [j]; split <;> omega
      have hv : a j = 2*j := by
        simp [a_final j hj1, residue_two_empty j (2*j-1) hjmod (by omega)]
      have hrec := hr.2 j hj1 hjm
      omega
  · rintro (rfl | hf)
    · constructor
      · decide
      · intro j hj hjlt; omega
    · constructor
      · exact hm
      · intro j hj hjlt
        have hv := late_value m hm hf
        have hb := a_bound j hj
        omega
#print axioms OMA.solution
