import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LonelyRunner.TranslatedWindow

/-- The retained integer speeds are 1,...,s−1 and s+1. -/
def retained (s w : ℤ) : Prop := 1 ≤ w ∧ w ≤ s+1 ∧ w ≠ s

private theorem retained_seed (s w : ℤ) (hs : 4 ≤ s) (hw : retained s w) (z : ℤ) :
    1/(s:ℝ) ≤ |(1/(s:ℝ))*w-z| := by
  have hs' : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hne : w-s*z ≠ 0 := by
    obtain ⟨hw₁,hw₂,hw₃⟩ := hw
    intro he
    by_cases h : z ≤ 0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s by omega) h]
    · by_cases hz : z=1
      · subst z
        omega
      · nlinarith [mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ z-2 by omega)]
  have h₁ : 1 ≤ |w-s*z| := by have := abs_pos.mpr hne; omega
  have h₁' : (1:ℝ) ≤ |(w:ℝ)-(s:ℝ)*z| := by exact_mod_cast h₁
  rw [show (1/(s:ℝ))*w-z = ((w:ℝ)-s*z)/s by field_simp,abs_div,abs_of_pos hs']
  exact div_le_div_of_nonneg_right h₁' hs'.le

/-- Integer and half-integer phase translates cannot both have nearest
integer distance strictly below one quarter. -/
private theorem antipodal (x : ℝ) (l : ℤ) :
    (∀ z : ℤ, 1/4 ≤ |x-z|) ∨ (∀ z : ℤ, 1/4 ≤ |(x+l+1/2)-z|) := by
  by_contra! h
  obtain ⟨⟨a,ha⟩,b,hb⟩ := h
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  by_cases h : b ≤ a+l
  · have h' : (b:ℝ) ≤ a+l := by exact_mod_cast h
    linarith
  · have h' : (a:ℝ)+l+1 ≤ b := by exact_mod_cast (show a+l+1 ≤ b by omega)
    linarith

/-- One of two times on the pair grid 1+(s−1) has clearance at least
1/s, for every odd P and positive even Q. -/
theorem two_centers (s P Q : ℤ) (hs : 4 ≤ s) (hQ : 0 < Q)
    (heven : 2 ∣ Q) (hodd : Odd P) :
    ∃ a : ℤ, (a=1 ∨ a=1+(Q/2)*s) ∧
      1/(s:ℝ) ≤ (a:ℝ)/s ∧
      (∀ w : ℤ, retained s w → ∀ z : ℤ, 1/(s:ℝ) ≤ |((a:ℝ)/s)*w-z|) ∧
      ∀ z : ℤ, 1/(s:ℝ) ≤ |((a:ℝ)/s)*((P:ℝ)/Q)-z| := by
  obtain ⟨h,hh⟩ := heven
  obtain ⟨l,hl⟩ := hodd
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hh' : 0 ≤ (h:ℝ) := by exact_mod_cast (show 0 ≤ h by omega)
  let V := (P:ℝ)/Q
  have hphase : (h:ℝ)*V = l+1/2 := by
    dsimp [V]
    have hp' : (P:ℝ)=2*l+1 := by exact_mod_cast hl
    have hq' : (Q:ℝ)=2*h := by exact_mod_cast hh
    field_simp
    rw [hp',hq']
    ring
  have hgap : (1:ℝ)/s ≤ 1/4 := by
    apply (div_le_div_iff₀ hs' (by norm_num)).mpr
    exact_mod_cast (by omega : 1*4 ≤ 1*s)
  have hseed := antipodal ((1/(s:ℝ))*V) l
  rcases hseed with h₀ | h₁
  · refine ⟨1,Or.inl rfl,by simp,?_,?_⟩
    · intro w hw z
      simpa only [Int.cast_one] using retained_seed s w hs hw z
    · intro z
      simpa only [Int.cast_one] using hgap.trans (h₀ z)
  · let a := 1+h*s
    have ht : (a:ℝ)/s=1/s+h := by dsimp [a]; push_cast; field_simp
    have he : Q/2=h := by omega
    refine ⟨a,Or.inr (by rw [he]),?_,?_,?_⟩
    · rw [ht]; linarith
    · intro w hw z
      rw [ht,show ((1/(s:ℝ))+h)*w-z = (1/(s:ℝ))*w-((z-h*w:ℤ):ℝ) by push_cast; ring]
      exact retained_seed s w hs hw (z-h*w)
    · intro z
      change 1/(s:ℝ) ≤ |((a:ℝ)/s)*V-z|
      rw [ht,add_mul,hphase]
      simpa only [add_assoc] using hgap.trans (h₁ z)

/-- The whole closed interval of radius (1/s−1/(s+2))/V around the
chosen center clears both the retained runners and the fastest runner. -/
theorem translated_window (s P Q : ℤ) (hs : 4 ≤ s) (hQ : 0 < Q)
    (heven : 2 ∣ Q) (hodd : Odd P) (hlarge : Q*(s+1)<P) :
    ∃ a : ℤ, (a=1 ∨ a=1+(Q/2)*s) ∧
      let T := (a:ℝ)/s
      let V := (P:ℝ)/Q
      let ε := (1/(s:ℝ)-1/((s:ℝ)+2))/V
      0 < ε ∧ ∀ t : ℝ, |t-T| ≤ ε → 0 ≤ t ∧
        ∀ v : ℝ, ((∃ w : ℤ, retained s w ∧ v=w) ∨ v=V) →
        ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |t*v-z| := by
  obtain ⟨a,ha,hT,hcore,hfast⟩ := two_centers s P Q hs hQ heven hodd
  let T := (a:ℝ)/s
  let V := (P:ℝ)/Q
  let ε := (1/(s:ℝ)-1/((s:ℝ)+2))/V
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hmax : (s:ℝ)+1<V := by
    apply (lt_div_iff₀ hQ').mpr
    exact_mod_cast (show (s+1)*Q<P by rwa [mul_comm])
  have hV : 0<V := by linarith
  have hδ : 0 < (1:ℝ)/((s:ℝ)+2) := by positivity
  have hslack : 0 < 1/(s:ℝ) - 1/((s:ℝ)+2) := by
    apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt hs' (by linarith)
  have hε : 0<ε := div_pos hslack hV
  have hεV : ε*V = 1/(s:ℝ)-1/((s:ℝ)+2) := div_mul_cancel₀ _ hV.ne'
  have hεsmall : ε ≤ 1/(s:ℝ) := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ V-1 by linarith)]
  refine ⟨a,ha,hε,?_⟩
  intro t ht
  change |t-T| ≤ ε at ht
  refine ⟨by have := (abs_le.mp ht).1; change 1/(s:ℝ) ≤ T at hT; linarith,?_⟩
  intro v hv z
  obtain ⟨hv₀,hvV,hclear⟩ : 0 ≤ v ∧ v ≤ V ∧ 1/(s:ℝ) ≤ |T*v-z| := by
    rcases hv with ⟨w,hw,rfl⟩ | hv
    · have hw₀ := hw.1
      have hw₁ := hw.2.1
      exact ⟨by exact_mod_cast (show (0:ℤ) ≤ w by omega),
        le_trans (by exact_mod_cast hw₁ : (w:ℝ) ≤ s+1) hmax.le, hcore w hw z⟩
    · subst v
      exact ⟨hV.le,le_rfl,hfast z⟩
  have ht' : |T-t| ≤ ε := by rw [abs_sub_comm]; exact ht
  have hshift := mul_le_mul ht' hvV hv₀ hε.le
  have htriangle : |T*v-z| ≤ |T-t| * v + |t*v-z| := by
    calc
      _ = |(T-t)*v+(t*v-z)| := by congr 1; ring
      _ ≤ |(T-t)*v| + |t*v-z| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_of_nonneg hv₀]
  linarith

#print axioms two_centers
#print axioms translated_window

end LonelyRunner.TranslatedWindow
