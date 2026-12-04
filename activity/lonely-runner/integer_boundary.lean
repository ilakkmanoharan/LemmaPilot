import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer-speed boundary s=6, V=12 has exactly four witness
times modulo one and no positive-length interval of simultaneous clearance. -/

namespace LonelyRunner.IntegerBoundary

abbrev speed (v : ℤ) : Prop := v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=7 ∨ v=12

def good (t : ℝ) : Prop := ∀ v : ℤ, speed v → ∀ z : ℤ, 1/8 ≤ |(v:ℝ)*t-z|

/-- Outside the open forbidden band, crossing its left endpoint forces
the phase to have reached its right endpoint. -/
private theorem pass {t : ℝ} (h : good t) (v z : ℤ) (hv : speed v)
    (hl : (z:ℝ)-1/8 < v*t) : (z:ℝ)+1/8 ≤ v*t := by
  have hh := h v hv z
  by_contra! he
  have : |(v:ℝ)*t-z| < 1/8 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem half_period (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (h : good t) :
    t=1/8 ∨ t=3/8 := by
  have hs := h 1 (by decide) 0
  simp [abs_of_nonneg ht] at hs
  by_cases h₁ : t ≤ 1/8
  · exact Or.inl (by linarith)
  right
  have skip (v z : ℤ) (hv : speed v) := pass h v z hv
  have h₂ := skip 7 1 (by decide) (by push_cast; linarith)
  have h₃ := skip 12 2 (by decide) (by push_cast at *; linarith)
  have h₄ := skip 5 1 (by decide) (by push_cast at *; linarith)
  have h₅ := skip 4 1 (by decide) (by push_cast at *; linarith)
  have h₆ := skip 7 2 (by decide) (by push_cast at *; linarith)
  have h₇ := skip 3 1 (by decide) (by push_cast at *; linarith)
  by_contra h'
  have h₇' : 3/8 < t := lt_of_le_of_ne (by push_cast at h₇; linarith) (Ne.symm h')
  have h₈ := skip 5 2 (by decide) (by push_cast at *; linarith)
  have h₉ := skip 7 3 (by decide) (by push_cast at *; linarith)
  have h₁₀ := skip 2 1 (by decide) (by push_cast at *; linarith)
  push_cast at *
  linarith

private theorem reflect (t : ℝ) (h : good t) : good (1-t) := by
  intro v hv z
  have he : (v:ℝ)*(1-t)-z = -((v:ℝ)*t-((v-z:ℤ):ℝ)) := by push_cast; ring
  rw [he,abs_neg]
  exact h v hv (v-z)

theorem good_iff (t : ℝ) : good t ↔ ∃ k : ℤ, 8*t=2*(k:ℝ)+1 := by
  constructor
  · intro h
    let n := ⌊t⌋
    let x := t-(n:ℝ)
    have hx : 0 ≤ x := sub_nonneg.mpr (Int.floor_le t)
    have hx' : x < 1 := by simpa only [x,n,Int.fract] using Int.fract_lt_one t
    have hh : good x := by
      intro v hv z
      have he : (v:ℝ)*x-z=(v:ℝ)*t-((z+v*n:ℤ):ℝ) := by dsimp [x]; push_cast; ring
      rw [he]
      exact h v hv (z+v*n)
    by_cases hx₂ : x ≤ 1/2
    · rcases half_period x hx hx₂ hh with h₁ | h₁
      · exact ⟨4*n,by push_cast; dsimp [x] at h₁; linarith⟩
      · exact ⟨4*n+1,by push_cast; dsimp [x] at h₁; linarith⟩
    · rcases half_period (1-x) (by linarith) (by linarith) (reflect x hh) with h₁ | h₁
      · exact ⟨4*n+3,by push_cast; dsimp [x] at h₁; linarith⟩
      · exact ⟨4*n+2,by push_cast; dsimp [x] at h₁; linarith⟩
  · rintro ⟨k,hk⟩ v hv z
    have hne : v*(2*k+1) ≠ 8*z := by
      rcases hv with h | h | h | h | h | h | h <;> subst v <;> omega
    have h₁ : 1 ≤ |v*(2*k+1)-8*z| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega
    have h₂ : (1:ℝ) ≤ |(v:ℝ)*(2*(k:ℝ)+1)-8*(z:ℝ)| := by exact_mod_cast h₁
    have he : (v:ℝ)*(2*(k:ℝ)+1)-8*(z:ℝ)=8*((v:ℝ)*t-z) := by rw [←hk]; ring
    rw [he,abs_mul] at h₂
    norm_num at h₂
    linarith

/-- In this example every genuine time interval contains a bad time. -/
theorem no_positive_interval (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Icc a b, ¬ good t := by
  by_contra! h
  have ha := (good_iff a).mp (h a ⟨le_rfl,hab.le⟩)
  let y := min b (a+1/8)
  have hay : a < y := lt_min hab (by linarith)
  have hyb : y ≤ b := min_le_left _ _
  have hya : y ≤ a+1/8 := min_le_right _ _
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := (good_iff y).mp (h y ⟨hay.le,hyb⟩)
  have hkl' : (k:ℝ)<l := by linarith
  have hkl : k<l := by exact_mod_cast hkl'
  have hstep : (k:ℝ)+1≤l := by exact_mod_cast (show k+1≤l by omega)
  linarith

#print axioms good_iff
#print axioms no_positive_interval

end LonelyRunner.IntegerBoundary
