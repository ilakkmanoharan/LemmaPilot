import half_integer_grids
import rational_star_survival
import Mathlib.Data.Nat.Prime.Basic

/-! Exact test for a specified fastest-pair grid of odd denominator, and
an infinite family of surviving intervals for each even rational denominator. -/

namespace LonelyRunner.HalfIntegerConverse

/-- A signed error and a unit inverse give a successful normalized grid.
This direction applies to either parity of the grid denominator. -/
theorem grid_of_bezout_error (s q w e u z : ℤ) (hs : 2 ≤ s)
    (hw : 2 ≤ w ∧ w ≤ s+1) (hunit : w*u = s*z+1)
    (he : 1 ≤ e) (herr : (s+2)*e < q) (hcong : s ∣ q-e*w)
    (hmargin : (s+2)*(e*w) ≤ 2*q) : ∃ A : ℤ, CoreGrid s q A := by
  obtain ⟨k,hk⟩ := hcong
  let p := -u
  let c := -z
  have hinv : s*c=p*w+1 := by dsimp [p,c]; linarith only [hunit]
  let A := k*p+e*c
  refine ⟨A,?_⟩
  intro v hv hvs hne l
  let D := A*v-q*l
  let d := p*v-s*l
  have hA : s*A = q*p+e := by
    dsimp [A]
    linear_combination e * hinv - p * hk
  have hD : s*D = q*d+e*v := by
    dsimp [D,d]
    linear_combination v * hA
  have hdv : v+w*d = s*(c*v-w*l) := by
    dsimp [d]
    linear_combination -v * hinv
  change q ≤ (s+2)*|D|
  have hepos : 0 ≤ e := by omega
  have hvpos : 0 ≤ v := by omega
  have hqpos : 0 ≤ q := by nlinarith [mul_nonneg (show 0 ≤ s+2 by omega) hepos]
  have hev : e*v < q := by
    have := mul_le_mul_of_nonneg_left (show v ≤ s+2 by omega) hepos
    linarith
  have bound (h : q ≤ s*|D|) : q ≤ (s+2)*|D| := by
    nlinarith [abs_nonneg D]
  by_cases hdpos : 1 ≤ d
  · apply bound
    have := mul_le_mul_of_nonneg_left hdpos hqpos
    have ha := mul_le_mul_of_nonneg_left (le_abs_self D) (show 0 ≤ s by omega)
    linarith [mul_nonneg hepos hvpos]
  by_cases hdneg : d ≤ -2
  · apply bound
    have := mul_le_mul_of_nonneg_left hdneg hqpos
    have ha := mul_le_mul_of_nonneg_left (neg_le_abs D) (show 0 ≤ s by omega)
    linarith
  by_cases hd0 : d = 0
  · rw [hd0] at hdv
    simp only [mul_zero, add_zero] at hdv
    have : v-s = s*(c*v-w*l-1) := by linear_combination hdv
    have := multiple_within_range (by omega : 0 < s) this (by omega) (by omega)
    omega
  · have hd : d = -1 := by omega
    rw [hd] at hdv hD
    have hsub : v-w = s*(c*v-w*l) := by linarith only [hdv]
    have hvw : v ≤ w := by
      by_contra! hlt
      have := multiple_within_range (by omega : 0 < s) hsub (by omega) (by omega)
      omega
    have hew := mul_le_mul_of_nonneg_left hvw hepos
    have hMv := mul_le_mul_of_nonneg_left hew (show 0 ≤ s+2 by omega)
    have hid : s*((s+2)*(-D)-q) = 2*q-(s+2)*(e*v) := by
      linear_combination -(s+2)*hD
    have hn : 0 ≤ (s+2)*(-D)-q := by
      by_contra! h
      have := mul_neg_of_pos_of_neg (by omega : 0 < s) h
      linarith only [hid, this, hMv, hmargin]
    have ha := mul_le_mul_of_nonneg_left (neg_le_abs D) (show 0 ≤ s+2 by omega)
    linarith

/-- The inverse may instead be supplied by the coprimality check. -/
theorem grid_of_coprime_error (s q w e : ℤ) (hs : 2 ≤ s)
    (hw : 2 ≤ w ∧ w ≤ s+1) (hg : Int.gcd w s = 1)
    (he : 1 ≤ e) (herr : (s+2)*e < q) (hcong : s ∣ q-e*w)
    (hmargin : (s+2)*(e*w) ≤ 2*q) : ∃ A : ℤ, CoreGrid s q A := by
  have bez := Int.gcd_eq_gcd_ab w s
  rw [hg] at bez
  apply grid_of_bezout_error s q w e (Int.gcdA w s) (-(Int.gcdB w s)) hs hw _ he herr hcong hmargin
  push_cast at bez
  linarith only [bez]

#print axioms grid_of_bezout_error
#print axioms grid_of_coprime_error

end LonelyRunner.HalfIntegerConverse

namespace LonelyRunner.HalfIntegerObstruction

/-- Divisibility of s by the primes below 4Q rules out every odd grid
of denominator below 2Q(s+2) for the retained integer speeds. -/
theorem general_odd_grid (s Q q A : ℤ) (hs : 3 ≤ s) (hQ : 2 ≤ Q)
    (hq : 0 < q) (hodd : ¬ 2 ∣ q) (hcap : q < 2*Q*(s+2))
    (hprimes : ∀ p : ℕ, p.Prime → (p:ℤ) < 4*Q → (p:ℤ) ∣ s) :
    ¬ (∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|) := by
  intro hcore
  have heven := hprimes 2 Nat.prime_two (by omega)
  obtain ⟨w,e,hw,_,hg,he,_,_,hsize⟩ := odd_grid_necessary s q A hs heven hq hodd hcore
  have hw' : w ≤ e*w := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (show 0 ≤ w by omega)
  have hupper : w < 4*Q := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (h.trans hw') (show 0 ≤ s+2 by omega)
    nlinarith only [hcap,hsize,this]
  let p := w.toNat.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ w.toNat := Nat.minFac_dvd _
  have hple := Nat.le_of_dvd (show 0 < w.toNat by omega) hpd
  have hwi : (w.toNat:ℤ) = w := Int.toNat_of_nonneg (by omega)
  have hdw : (p:ℤ) ∣ w := hwi ▸ Int.natCast_dvd_natCast.mpr hpd
  have hpone := Int.dvd_gcd hdw (hprimes p hp (by omega))
  rw [hg] at hpone
  exact hp.not_dvd_one hpone

#print axioms general_odd_grid

end LonelyRunner.HalfIntegerObstruction

namespace LonelyRunner.HalfIntegerGrid

/-- The real time and every circle-distance condition for a fixed partner. -/
def worksWith (s b : ℤ) (V : ℝ) : Prop :=
  ∃ k : ℤ, 0 ≤ k ∧
    let t := (k : ℝ)/(V+b)
    0 ≤ t ∧
    (∀ v : ℤ, retained s v → ∀ z : ℤ, 1/((s : ℝ)+2) ≤ |t*v-z|) ∧
    ∀ z : ℤ, 1/((s : ℝ)+2) ≤ |t*V-z|

private theorem rational_grid_reduction (s P Q b : ℤ) (hs : 3 ≤ s) (hQ : 0 < Q)
    (hlo : Q*(s+1) < P) (hb : retained s b)
    (hworks : worksWith s b ((P:ℝ)/Q)) :
    ∃ A : ℤ, LonelyRunner.HalfIntegerConverse.CoreGrid s (P+Q*b) A := by
  obtain ⟨k,_,_,hcore,_⟩ := hworks
  have hp : 0 < P := lt_trans (mul_pos hQ (by omega)) hlo
  have hb₁ := hb.1
  have hq : 0 < P+Q*b := add_pos hp (mul_pos hQ (by omega))
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq' : (0:ℝ) < (P+Q*b : ℤ) := by exact_mod_cast hq
  have hd : (0:ℝ) < (P:ℝ)/Q+b := add_pos
    (div_pos (by exact_mod_cast hp) hQ') (by exact_mod_cast (show 0 < b by omega))
  have ht : (k:ℝ)/((P:ℝ)/Q+b) = ((Q*k:ℤ):ℝ)/(P+Q*b : ℤ) := by
    push_cast at hq' ⊢
    field_simp
  refine ⟨Q*k,?_⟩
  intro v h₁ h₂ h₃
  have hv : retained s v := ⟨h₁,h₂,h₃⟩
  apply (ratio_clear (s+2) (P+Q*b) (Q*k) v (by omega) hq).mpr
  intro z
  have h := hcore v hv z
  rw [ht] at h
  simpa using h

end LonelyRunner.HalfIntegerGrid

namespace LonelyRunner.HalfIntegerGrid

/-- Lift an arbitrary clearing numerator on the reduced grid P+Q*b to a
nonnegative numerator on the actual fastest pair V+b, with V=P/Q. -/
theorem rational_grid_lift (s P Q b : ℤ) (hs : 3 ≤ s) (hQ : 0 < Q)
    (hcop : Int.gcd Q P = 1) (hlo : Q*(s+1)<P)
    (hb : retained s b)
    (hcore : ∃ A : ℤ, ∀ v : ℤ, retained s v → ∀ z : ℤ,
      P+Q*b ≤ (s+2)*|A*v-(P+Q*b)*z|) :
    ∃ k : ℤ, 0 ≤ k ∧
      let V := (P:ℝ)/Q
      let t := (k:ℝ)/(V+b)
      0 ≤ t ∧
      (∀ v : ℤ, retained s v → ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |t*v-z|) ∧
      ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |t*V-z| := by
  obtain ⟨A,hA⟩ := hcore
  let q := P+Q*b
  have hP : 0 < P := lt_trans (mul_pos hQ (by omega)) hlo
  have hb' : 0 < b := lt_of_lt_of_le (by decide : (0:ℤ)<1) hb.1
  have hq : 0 < q := add_pos hP (mul_pos hQ hb')
  let u := Int.gcdA Q P
  let z := Int.gcdB Q P
  have hbez : Q*u+P*z = 1 := by
    have h := Int.gcd_eq_gcd_ab Q P
    rw [hcop] at h
    exact h.symm
  let c := A*(u-b*z)
  let k := c%q
  let n := A*z+Q*(c/q)
  have hk : 0 ≤ k := Int.emod_nonneg c hq.ne'
  have hmod : k+q*(c/q) = c := Int.emod_add_mul_ediv c q
  have hmul : Q*k = A-q*n := by
    dsimp [n]
    calc
      Q*k = Q*c - q*(Q*(c/q)) := by linear_combination Q*hmod
      _ = A - q*(A*z+Q*(c/q)) := by
        dsimp [c,q]
        linear_combination A*hbez
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let V := (P:ℝ)/Q
  have hV : 0 < V := div_pos hP' hQ'
  have hd : 0 < V+(b:ℝ) := add_pos hV (by exact_mod_cast hb')
  let t := (k:ℝ)/(V+b)
  have htime : t = ((Q*k:ℤ):ℝ)/q := by
    dsimp [t,V,q]
    push_cast at hq' ⊢
    field_simp
  have hret (v : ℤ) (hv : retained s v) (l : ℤ) :
      1/((s:ℝ)+2) ≤ |t*v-l| := by
    rw [htime]
    have hh : ∀ l : ℤ, q ≤ (s+2)*|(Q*k)*v-q*l| := by
      intro l
      rw [show (Q*k)*v-q*l = A*v-q*(n*v+l) by rw [hmul]; ring]
      exact hA v hv (n*v+l)
    simpa using (ratio_clear (s+2) q (Q*k) v (by omega) hq).mp hh l
  refine ⟨k,hk,div_nonneg (by exact_mod_cast hk) hd.le,hret,?_⟩
  intro l
  change 1/((s:ℝ)+2) ≤ |t*V-l|
  have hsum : t*(V+b) = k := div_mul_cancel₀ _ hd.ne'
  rw [show t*V-l = -(t*b-((k-l:ℤ):ℝ)) by
    push_cast
    linarith [mul_add t V (b:ℝ)],abs_neg]
  exact hret b hb (k-l)

#print axioms rational_grid_lift

end LonelyRunner.HalfIntegerGrid

namespace LonelyRunner.HalfIntegerGrid

/-- A finite test for a fixed odd denominator of the integer speed grid. -/
def unitTest (s q : ℤ) : Prop :=
  ∃ w e : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ Int.gcd w s = 1 ∧ 1 ≤ e ∧
    (s+2)*e < q ∧ s ∣ q-e*w ∧ (s+2)*e*w ≤ 2*q

theorem modular_grid_iff (s q : ℤ) (hs : 3 ≤ s) (heven : 2 ∣ s) (hq : 0 < q)
    (hodd : ¬2 ∣ q) : (∃ A, LonelyRunner.HalfIntegerConverse.CoreGrid s q A) ↔ unitTest s q := by
  constructor
  · rintro ⟨A,hA⟩
    exact LonelyRunner.HalfIntegerObstruction.odd_grid_necessary s q A hs heven hq hodd hA
  · rintro ⟨w,e,hw,hws,hg,he,herr,hcong,hcap⟩
    exact LonelyRunner.HalfIntegerConverse.grid_of_coprime_error s q w e (by omega)
      ⟨hw,hws⟩ hg he herr hcong (by simpa only [mul_assoc] using hcap)

/-- The chosen partner b works for the actual fastest speed P/Q exactly when
the unit test succeeds for q=P+Q*b. There is no upper bound on P/Q here. -/
theorem partner_iff (s P Q b : ℤ) (hs : 3 ≤ s) (heven : 2 ∣ s) (hQ : 0 < Q)
    (hcop : Int.gcd Q P = 1) (hlo : Q*(s+1) < P) (hb : retained s b)
    (hodd : ¬2 ∣ P+Q*b) : worksWith s b ((P:ℝ)/Q) ↔ unitTest s (P+Q*b) := by
  have hP : 0 < P := lt_trans (mul_pos hQ (by omega)) hlo
  have hq : 0 < P+Q*b := add_pos hP (mul_pos hQ hb.1)
  rw [← modular_grid_iff s (P+Q*b) hs heven hq hodd]
  constructor
  · exact rational_grid_reduction s P Q b hs hQ hlo hb
  · rintro ⟨A,hA⟩
    exact rational_grid_lift s P Q b hs hQ hcop hlo hb
      ⟨A,fun v hv => hA v hv.1 hv.2.1 hv.2.2⟩

/-- An infinite family for each even denominator Q. Every fastest-pair grid
fails, yet every point of this positive-length slow window clears all speeds. -/
theorem prime_family_survival (s P Q : ℤ) (hs : 4 ≤ s) (hQ : 2 ≤ Q) (hQe : 2 ∣ Q)
    (hPo : ¬2 ∣ P) (hlo : Q*(s+1) < P) (hhi : P < Q*(s+2))
    (hprimes : ∀ p : ℕ, p.Prime → (p:ℤ) < 4*Q → (p:ℤ) ∣ s) :
    let V := (P:ℝ)/Q
    (∀ b : ℤ, retained s b → ¬worksWith s b V) ∧
    LonelyRunner.RationalStarSurvival.leftTime s < 1/(s:ℝ) ∧
    1/(s:ℝ) < LonelyRunner.RationalStarSurvival.rightTime s ∧
    ∀ t ∈ Set.Icc (LonelyRunner.RationalStarSurvival.leftTime s)
      (LonelyRunner.RationalStarSurvival.rightTime s),
      0 < t ∧ ∀ v : ℝ, LonelyRunner.RationalStarSurvival.bandSpeeds s V v →
        ∀ z : ℤ, 1/((s:ℝ)+2) ≤ |v*t-z| := by
  dsimp only
  have hQ' : (0:ℝ) < Q := by exact_mod_cast (show (0:ℤ) < Q by omega)
  have hl : (s:ℝ)+1 < (P:ℝ)/Q := by
    apply (lt_div_iff₀ hQ').mpr
    exact_mod_cast (show (s+1)*Q < P by simpa only [mul_comm] using hlo)
  have hr : (P:ℝ)/Q < (s:ℝ)+2 := by
    apply (div_lt_iff₀ hQ').mpr
    exact_mod_cast (show P < (s+2)*Q by simpa only [mul_comm] using hhi)
  obtain ⟨hl₁,hr₁⟩ := LonelyRunner.RationalStarSurvival.interior s (by omega)
  refine ⟨?_,hl₁,hr₁,fun t ht =>
    LonelyRunner.RationalStarSurvival.clears_replacement_window s hs _ hl.le hr.le t ht⟩
  intro b hb hworks
  have hP : 0 < P := lt_trans (mul_pos (by omega) (by omega)) hlo
  have hq : 0 < P+Q*b := add_pos hP (mul_pos (by omega) hb.1)
  have hcap : P+Q*b < 2*Q*(s+2) := by
    have hb₂ := hb.2.1
    have hm := mul_lt_mul_of_pos_left (show b < s+2 by omega) (show 0 < Q by omega)
    linarith
  have hodd : ¬2 ∣ P+Q*b := by
    intro h
    exact hPo ((dvd_add_left (dvd_mul_of_dvd_left hQe b)).mp h)
  obtain ⟨A,hA⟩ := rational_grid_reduction s P Q b (by omega) (by omega) hlo hb hworks
  exact LonelyRunner.HalfIntegerObstruction.general_odd_grid s Q _ A (by omega) hQ hq hodd hcap hprimes hA

#print axioms modular_grid_iff
#print axioms partner_iff
#print axioms prime_family_survival

end LonelyRunner.HalfIntegerGrid

namespace LonelyRunner.HalfIntegerGrid

/-- Factor a candidate product x instead of searching separately for a
unit w and an error e. This arithmetic equivalence does not assume q odd. -/
theorem unitTest_iff_prime_factor (s q : ℤ) (hs : 3 ≤ s) (heven : 2 ∣ s) :
    unitTest s q ↔
      ∃ x : ℤ, 1 ≤ x ∧ s ∣ q-x ∧ (s+2)*x ≤ 2*q ∧
        ∃ p : ℕ, p.Prime ∧ (p:ℤ) ≤ s+1 ∧ ¬(p:ℤ) ∣ s ∧ (p:ℤ) ∣ x := by
  constructor
  · rintro ⟨w,e,hw,hws,hg,he,_,hcong,hcap⟩
    let p := w.toNat.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ w.toNat := Nat.minFac_dvd _
    have hple := Nat.le_of_dvd (show 0 < w.toNat by omega) hpd
    have hwi : (w.toNat:ℤ) = w := Int.toNat_of_nonneg (by omega)
    have hdw : (p:ℤ) ∣ w := hwi ▸ Int.natCast_dvd_natCast.mpr hpd
    have hpns : ¬(p:ℤ) ∣ s := by
      intro h
      have h1 := Int.dvd_gcd hdw h
      rw [hg] at h1
      exact hp.not_dvd_one h1
    exact ⟨e*w, by nlinarith [mul_nonneg (show 0 ≤ e-1 by omega) (show 0 ≤ w by omega)],
      hcong, by simpa only [mul_assoc] using hcap, p, hp, by omega, hpns,
      dvd_mul_of_dvd_right hdw e⟩
  · rintro ⟨x,hx,hcong,hcap,p,hp,hps,hpns,e,heq⟩
    have hpne : p ≠ 2 := by
      intro h
      subst p
      exact hpns heven
    have hp₂ := hp.two_le
    have hp₃ : (3:ℤ) ≤ p := by omega
    have he : 1 ≤ e := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p:ℤ) by omega) (show e ≤ 0 by omega)
      omega
    have hcop : Nat.Coprime p s.natAbs := hp.coprime_iff_not_dvd.mpr (by
      intro h
      exact hpns (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
    have hg : Int.gcd (p:ℤ) s = 1 := by
      simpa only [Int.gcd_def, Int.natAbs_natCast] using hcop.gcd_eq_one
    have hx' : x=e*p := by rw [heq, mul_comm]
    rw [hx'] at hcap hcong
    have herr : (s+2)*e < q := by
      have hpos : 0 < (s+2)*e := mul_pos (by omega) (by omega)
      have := mul_le_mul_of_nonneg_left hp₃ hpos.le
      nlinarith only [hcap,this,hpos]
    exact ⟨p,e, by omega, hps, hg, he, herr, hcong, by simpa only [mul_assoc] using hcap⟩

#print axioms unitTest_iff_prime_factor

end LonelyRunner.HalfIntegerGrid
