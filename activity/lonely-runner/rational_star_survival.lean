import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For s≥3 take relative speeds 1,...,s−1, s+1, s+3/2. There are
s+2 runners including the stationary runner. The time 1/s belongs
to the grid of the distinct slower pair 1 and s−1. In fact it lies
strictly inside the explicit surviving window below. -/

namespace LonelyRunner.RationalStarSurvival

def speeds (s : ℤ) (v : ℝ) : Prop :=
  (∃ j : ℤ, 1 ≤ j ∧ j < s ∧ v=j) ∨ v=s+1 ∨ v=s+3/2

noncomputable def leftTime (s : ℤ) : ℝ := ((s:ℝ)+3)/(((s:ℝ)+1)*(s+2))
noncomputable def rightTime (s : ℤ) : ℝ := ((s:ℝ)+1)/(((s:ℝ)-1)*(s+2))

private theorem band (x δ : ℝ) (k z : ℤ) (hlo : (k:ℝ)+δ ≤ x)
    (hhi : x ≤ k+1-δ) : δ ≤ |x-z| := by
  by_cases h : z ≤ k
  · have hz : (z:ℝ) ≤ k := by exact_mod_cast h
    linarith [le_abs_self (x-z)]
  · have hz : (k:ℝ)+1 ≤ z := by exact_mod_cast (show k+1 ≤ z by omega)
    linarith [neg_le_abs (x-z)]

/-- The successful pair time is strictly inside this window for all s≥3. -/
theorem interior (s : ℤ) (hs : 3 ≤ s) :
    leftTime s < 1/(s:ℝ) ∧ 1/(s:ℝ) < rightTime s := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have h₀ : (0:ℝ) < s := by linarith
  have h₁ : (0:ℝ) < s-1 := by linarith
  have h₂ : (0:ℝ) < s+1 := by linarith
  have h₃ : (0:ℝ) < s+2 := by linarith
  constructor
  · apply (div_lt_div_iff₀ (mul_pos h₂ h₃) h₀).mpr
    nlinarith
  · apply (div_lt_div_iff₀ h₀ (mul_pos h₁ h₃)).mpr
    nlinarith

/-- The lower endpoint is supplied by s+1 and the upper one by s−1.
Every speed clears 1/(s+2) throughout the entire closed window. -/
theorem clears_window (s : ℤ) (hs : 3 ≤ s) (t : ℝ)
    (ht : t ∈ Set.Icc (leftTime s) (rightTime s)) :
    0 < t ∧ ∀ v : ℝ, speeds s v → ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |v*t-z| := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : (0:ℝ) < s-1 := by linarith
  have h₂ : (0:ℝ) < s+1 := by linarith
  have h₃ : (0:ℝ) < s+2 := by linarith
  have hl := (div_le_iff₀ (mul_pos h₂ h₃)).mp ht.1
  have hr := (le_div_iff₀ (mul_pos h₁ h₃)).mp ht.2
  have hpos : 0 < t := lt_of_lt_of_le (div_pos (by linarith : (0:ℝ)<s+3) (mul_pos h₂ h₃)) ht.1
  let δ := 1/((s:ℝ)+2)
  have hδ : δ*((s:ℝ)+2) = 1 := div_mul_cancel₀ _ h₃.ne'
  have hsmallL : δ ≤ t := by
    apply (div_le_iff₀ h₃).mpr
    by_contra! hf
    nlinarith [mul_lt_mul_of_pos_left hf h₂]
  have hsmallR : (s-1)*t ≤ 1-δ := by
    apply (le_of_mul_le_mul_right ?_ h₃)
    nlinarith
  have hlargeL : 1+δ ≤ (s+1)*t := by
    apply (le_of_mul_le_mul_right ?_ h₃)
    nlinarith
  have hlargeR : (s+3/2)*t ≤ 2-δ := by
    have htr : t*((s:ℝ)+2) ≤ 2 := by
      by_contra! ht'
      nlinarith [mul_lt_mul_of_pos_right ht' h₁]
    apply (le_of_mul_le_mul_right ?_ h₃)
    nlinarith [mul_le_mul_of_nonneg_left htr (show (0:ℝ) ≤ s+3/2 by linarith)]
  refine ⟨hpos,?_⟩
  intro v hv z
  rcases hv with ⟨j,hj,hjs,rfl⟩ | hv | hv
  · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hjs' : (j:ℝ) ≤ s-1 := by exact_mod_cast (show j ≤ s-1 by omega)
    apply band _ _ 0
    · simp only [Int.cast_zero,zero_add]
      nlinarith [mul_le_mul_of_nonneg_right hj' hpos.le]
    · simp only [Int.cast_zero,zero_add]
      exact (mul_le_mul_of_nonneg_right hjs' hpos.le).trans hsmallR
  · subst v
    apply band _ _ 1
    · simpa only [Int.cast_one] using hlargeL
    · simp only [Int.cast_one]
      nlinarith
  · subst v
    apply band _ _ 1
    · simp only [Int.cast_one]
      nlinarith
    · simpa only [Int.cast_one,one_add_one_eq_two] using hlargeR

theorem pair_time (s : ℤ) (hs : 3 ≤ s) :
    let t := (1:ℝ)/(1+((s:ℝ)-1))
    0 < t ∧ ∀ v : ℝ, speeds s v → ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |v*t-z| := by
  dsimp only
  rw [show (1:ℝ)+((s:ℝ)-1) = s by ring]
  obtain ⟨hl,hr⟩ := interior s hs
  exact clears_window s hs (1/(s:ℝ)) ⟨hl.le,hr.le⟩

/-- Fixed slow speeds together with one replacement speed V. -/
def bandSpeeds (s : ℤ) (V v : ℝ) : Prop :=
  (∃ j : ℤ, 1 ≤ j ∧ j < s ∧ v=j) ∨ v=s+1 ∨ v=V

/-- The same closed window works simultaneously for every real replacement
speed V between s+1 and s+2 when s≥4. -/
theorem clears_replacement_window (s : ℤ) (hs : 4 ≤ s) (V : ℝ)
    (hlo : (s:ℝ)+1 ≤ V) (hhi : V ≤ (s:ℝ)+2) (t : ℝ)
    (ht : t ∈ Set.Icc (leftTime s) (rightTime s)) :
    0 < t ∧ ∀ v : ℝ, bandSpeeds s V v → ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |v*t-z| := by
  obtain ⟨hpos, hcore⟩ := clears_window s (by omega) t ht
  refine ⟨hpos, ?_⟩
  intro v hv z
  rcases hv with hj | h₁ | rfl
  · exact hcore v (Or.inl hj) z
  · exact hcore v (Or.inr (Or.inl h₁)) z
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s+2 := by linarith
  have hleft := (div_le_iff₀ (mul_pos (show (0:ℝ)<s+1 by linarith) hp)).mp ht.1
  have hright := (le_div_iff₀ (mul_pos (show (0:ℝ)<s-1 by linarith) hp)).mp ht.2
  have hlow : 1+1/((s:ℝ)+2) ≤ (s+1)*t := by
    apply le_of_mul_le_mul_right _ hp
    have h := div_mul_cancel₀ (1:ℝ) hp.ne'
    nlinarith
  have htop : ((s:ℝ)+2)*t ≤ 5/3 := by
    by_contra! h
    have hprod := mul_lt_mul_of_pos_right h (show (0:ℝ)<s-1 by linarith)
    nlinarith only [hprod, hright, hs']
  have hδ : 1/((s:ℝ)+2) ≤ 1/6 := by
    apply (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<6)).mpr
    linarith
  apply band _ _ 1
  · simp only [Int.cast_one]
    exact hlow.trans (mul_le_mul_of_nonneg_right hlo hpos.le)
  · simp only [Int.cast_one, one_add_one_eq_two]
    linarith [mul_le_mul_of_nonneg_right hhi hpos.le]

theorem replacement_pair_time (s : ℤ) (hs : 4 ≤ s) (V : ℝ)
    (hlo : (s:ℝ)+1 ≤ V) (hhi : V ≤ (s:ℝ)+2) :
    let t := (1:ℝ)/(1+((s:ℝ)-1))
    0 < t ∧ ∀ v : ℝ, bandSpeeds s V v → ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |v*t-z| := by
  dsimp only
  rw [show (1:ℝ)+((s:ℝ)-1) = s by ring]
  obtain ⟨hl,hr⟩ := interior s (by omega : 3 ≤ s)
  exact clears_replacement_window s hs V hlo hhi _ ⟨hl.le,hr.le⟩

#print axioms clears_replacement_window
#print axioms replacement_pair_time

#print axioms interior
#print axioms clears_window
#print axioms pair_time

end LonelyRunner.RationalStarSurvival
