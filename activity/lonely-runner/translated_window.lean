import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LonelyRunner.TranslatedWindow

/-- The retained integer speeds are 1,...,s−1 and s+1. -/
def retained (s w : ℤ) : Prop := 1 ≤ w ∧ w ≤ s+1 ∧ w ≠ s

private theorem retained_seed (s w : ℤ) (hs : 3 ≤ s) (hw : retained s w) (z : ℤ) :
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
      simpa only [Int.cast_one] using retained_seed s w (by omega) hw z
    · intro z
      simpa only [Int.cast_one] using hgap.trans (h₀ z)
  · let a := 1+h*s
    have ht : (a:ℝ)/s=1/s+h := by dsimp [a]; push_cast; field_simp
    have he : Q/2=h := by omega
    refine ⟨a,Or.inr (by rw [he]),?_,?_,?_⟩
    · rw [ht]; linarith
    · intro w hw z
      rw [ht,show ((1/(s:ℝ))+h)*w-z = (1/(s:ℝ))*w-((z-h*w:ℤ):ℝ) by push_cast; ring]
      exact retained_seed s w (by omega) hw (z-h*w)
    · intro z
      change 1/(s:ℝ) ≤ |((a:ℝ)/s)*V-z|
      rw [ht,add_mul,hphase]
      simpa only [add_assoc] using hgap.trans (h₁ z)

/-- A translate of any starting phase reaches within 1/(2Q) of a
half-integer phase. Its distance from every integer is at least
(Q−1)/(2Q). The index lies in a single period of Q integer shifts. -/
theorem rational_phase_shift (P Q : ℤ) (x : ℝ) (hQ : 0 < Q) (hc : Int.gcd P Q = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k < Q ∧
      ∀ z : ℤ, ((Q:ℝ)-1)/(2*Q) ≤ |x+(k:ℝ)*(P:ℝ)/Q-z| := by
  let target := (Q:ℝ)*(1/2-x)
  let n := round target
  let u := Int.gcdA P Q
  let v := Int.gcdB P Q
  let k := (n*u)%Q
  let l := -(n*v+P*((n*u)/Q))
  have hbez : 1=P*u+Q*v := by
    have h := Int.gcd_eq_gcd_ab P Q
    rw [hc] at h
    exact h
  have hk : k+Q*((n*u)/Q) = n*u := Int.emod_add_mul_ediv _ _
  have hPk : k*P=n+Q*l := by
    dsimp [l]
    linear_combination P*hk - n*hbez
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have h₂ : (0:ℝ) < 2*Q := mul_pos (by norm_num) hq
  have hround := abs_le.mp (abs_sub_round target)
  change -((1:ℝ)/2) ≤ target - (n:ℝ) ∧ target - (n:ℝ) ≤ 1/2 at hround
  have hphase : x+(k:ℝ)*(P:ℝ)/Q = (l:ℝ)+1/2+((n:ℝ)-target)/Q := by
    have hk' : (k:ℝ)*P=n+Q*l := by exact_mod_cast hPk
    dsimp [target]
    field_simp
    linarith only [hk']
  have hlow : ((Q:ℝ)-1)/(2*Q) ≤ 1/2+((n:ℝ)-target)/Q := by
    apply (div_le_iff₀ h₂).mpr
    field_simp
    linarith only [hround.2]
  have hhigh : 1/2+((n:ℝ)-target)/Q ≤ 1-((Q:ℝ)-1)/(2*Q) := by
    rw [le_sub_iff_add_le]
    field_simp
    linarith only [hround.1]
  refine ⟨k,Int.emod_nonneg _ hQ.ne',Int.emod_lt_of_pos _ hQ,?_⟩
  intro z
  rw [hphase]
  by_cases hz : z ≤ l
  · have hz' : (z:ℝ) ≤ l := by exact_mod_cast hz
    linarith only [hlow,hz',le_abs_self ((l:ℝ)+1/2+((n:ℝ)-target)/Q-z)]
  · have hz' : (l:ℝ)+1 ≤ z := by exact_mod_cast (show l+1 ≤ z by omega)
    linarith only [hhigh,hz',neg_le_abs ((l:ℝ)+1/2+((n:ℝ)-target)/Q-z)]

/-- Every nonintegral reduced rational speed permits an integer translate of
the slower pair time 1/s with full clearance at least 1/s, including s=3. -/
theorem rational_center_from_two (s P Q : ℤ) (hs : 3 ≤ s) (hQ : 2 ≤ Q) (hc : Int.gcd P Q = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k < Q ∧
      let T := 1/(s:ℝ)+k
      (∀ w : ℤ, retained s w → ∀ z : ℤ, 1/(s:ℝ) ≤ |T*w-z|) ∧
      ∀ z : ℤ, 1/(s:ℝ) ≤ |T*((P:ℝ)/Q)-z| := by
  let x := (1/(s:ℝ))*((P:ℝ)/Q)
  obtain ⟨k,hk₁,hk₂,hk⟩ := rational_phase_shift P Q x (by omega) hc
  refine ⟨k,hk₁,hk₂,?_,?_⟩
  · intro w hw z
    rw [show (1/(s:ℝ)+k)*w-z=(1/(s:ℝ))*w-((z-k*w:ℤ):ℝ) by push_cast; ring]
    exact retained_seed s w hs hw _
  · intro z
    have hz := hk z
    dsimp [x] at hz
    rw [add_mul, ←mul_div_assoc (k:ℝ) (P:ℝ) (Q:ℝ)]
    by_cases hc₀ : s=3 ∧ Q=2
    · obtain ⟨rfl,rfl⟩ := hc₀
      push_cast at hz ⊢
      norm_num at hz ⊢
      let a : ℤ := P+3*(k*P)-6*z
      have hid : (a:ℝ)=6*(((1:ℝ)/3)*(P/2)+k*P/2-z) := by
        dsimp [a]
        push_cast
        ring
      have hscale : |(a:ℝ)|=6*|((1:ℝ)/3)*(P/2)+k*P/2-z| := by
        rw [hid,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ))]
      have h₁ : (1:ℝ) < |(a:ℝ)| := by linarith
      have h₂ : (2:ℤ) ≤ |a| := by
        have h₁' : (1:ℤ) < |a| := by exact_mod_cast h₁
        omega
      have h₂' : (2:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast h₂
      linarith
    · have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
      have hq' : (2:ℝ) ≤ Q := by exact_mod_cast hQ
      have hbound : (1:ℝ)/s ≤ ((Q:ℝ)-1)/(2*Q) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        rcases (show 4 ≤ s ∨ 3 ≤ Q by omega) with hs₄ | hQ₃
        · have hs₄' : (4:ℝ) ≤ s := by exact_mod_cast hs₄
          nlinarith [mul_nonneg (show (0:ℝ) ≤ s-4 by linarith) (show (0:ℝ) ≤ Q-1 by linarith)]
        · have hQ₃' : (3:ℝ) ≤ Q := by exact_mod_cast hQ₃
          nlinarith [mul_nonneg (show (0:ℝ) ≤ s-3 by linarith) (show (0:ℝ) ≤ Q-1 by linarith)]
      exact hbound.trans hz

/-- All denominators Q≥3 admit an integer translate of the slower pair
time 1/s with full clearance at least 1/s, including the case s=3. -/
theorem rational_center (s P Q : ℤ) (hs : 3 ≤ s) (hQ : 3 ≤ Q) (hc : Int.gcd P Q = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k < Q ∧
      let T := 1/(s:ℝ)+k
      (∀ w : ℤ, retained s w → ∀ z : ℤ, 1/(s:ℝ) ≤ |T*w-z|) ∧
      ∀ z : ℤ, 1/(s:ℝ) ≤ |T*((P:ℝ)/Q)-z| := by
  exact rational_center_from_two s P Q hs (by omega) hc

private theorem window_from_center (s : ℤ) (hs : 3 ≤ s) (V T : ℝ)
    (hmax : (s:ℝ)+1 < V) (hT : 1/(s:ℝ) ≤ T)
    (hcore : ∀ w : ℤ, retained s w → ∀ z : ℤ, 1/(s:ℝ) ≤ |T*w-z|)
    (hfast : ∀ z : ℤ, 1/(s:ℝ) ≤ |T*V-z|) :
    let ε := (1/(s:ℝ)-1/((s:ℝ)+2))/V
    0 < ε ∧ ∀ t : ℝ, |t-T| ≤ ε → 0 ≤ t ∧
      ∀ v : ℝ, ((∃ w : ℤ, retained s w ∧ v=w) ∨ v=V) →
      ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |t*v-z| := by
  let ε := (1/(s:ℝ)-1/((s:ℝ)+2))/V
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hV : 0<V := by linarith
  have hδ : 0 < (1:ℝ)/((s:ℝ)+2) := by positivity
  have hslack : 0 < 1/(s:ℝ) - 1/((s:ℝ)+2) := by
    apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt hs' (by linarith)
  have hε : 0<ε := div_pos hslack hV
  have hεV : ε*V = 1/(s:ℝ)-1/((s:ℝ)+2) := div_mul_cancel₀ _ hV.ne'
  have hεsmall : ε ≤ 1/(s:ℝ) := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ V-1 by linarith)]
  refine ⟨hε,?_⟩
  intro t ht
  change |t-T| ≤ ε at ht
  refine ⟨by have := (abs_le.mp ht).1; linarith,?_⟩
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
  refine ⟨a,ha,window_from_center s (by omega) _ _ ?_ hT hcore hfast⟩
  apply (lt_div_iff₀ (by exact_mod_cast hQ : (0:ℝ) < Q)).mpr
  exact_mod_cast (show (s+1)*Q < P by rwa [mul_comm])

/-- For every reduced denominator Q≥2, a time T on the slower-pair grid
1+(s−1)=s is the center of an explicit nonnegative surviving interval. -/
theorem rational_translated_window_from_two (s P Q : ℤ) (hs : 3 ≤ s) (hQ : 2 ≤ Q)
    (hc : Int.gcd P Q = 1) (hlarge : Q*(s+1) < P) :
    ∃ k : ℤ, 0 ≤ k ∧ k < Q ∧
      let T := 1/(s:ℝ)+k
      let V := (P:ℝ)/Q
      let ε := (1/(s:ℝ)-1/((s:ℝ)+2))/V
      0 < ε ∧ ∀ t : ℝ, |t-T| ≤ ε → 0 ≤ t ∧
        ∀ v : ℝ, ((∃ w : ℤ, retained s w ∧ v=w) ∨ v=V) →
          ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |t*v-z| := by
  obtain ⟨k,hk₁,hk₂,hcore,hfast⟩ := rational_center_from_two s P Q hs hQ hc
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0<Q by omega)
  refine ⟨k,hk₁,hk₂,window_from_center s hs _ _ ?_ ?_ hcore hfast⟩
  · apply (lt_div_iff₀ hq).mpr
    exact_mod_cast (show (s+1)*Q < P by rwa [mul_comm])
  · have hk : (0:ℝ) ≤ k := by exact_mod_cast hk₁
    linarith

/-- For each reduced denominator Q≥3, a time T on the slower-pair grid
1+(s−1)=s is the center of an explicit nonnegative surviving interval. -/
theorem rational_translated_window (s P Q : ℤ) (hs : 3 ≤ s) (hQ : 3 ≤ Q)
    (hc : Int.gcd P Q = 1) (hlarge : Q*(s+1) < P) :
    ∃ k : ℤ, 0 ≤ k ∧ k < Q ∧
      let T := 1/(s:ℝ)+k
      let V := (P:ℝ)/Q
      let ε := (1/(s:ℝ)-1/((s:ℝ)+2))/V
      0 < ε ∧ ∀ t : ℝ, |t-T| ≤ ε → 0 ≤ t ∧
        ∀ v : ℝ, ((∃ w : ℤ, retained s w ∧ v=w) ∨ v=V) →
          ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |t*v-z| := by
  exact rational_translated_window_from_two s P Q hs (by omega) hc hlarge

#print axioms rational_center_from_two
#print axioms rational_translated_window_from_two
#print axioms rational_phase_shift
#print axioms rational_center
#print axioms rational_translated_window

#print axioms two_centers
#print axioms translated_window

end LonelyRunner.TranslatedWindow
