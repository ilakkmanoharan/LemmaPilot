import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fastest-pair classification for the stationary-observer family with speeds
1,...,s−1, s+1, s+3/2. The main statement is `all_fastest_fail_iff` below. -/

/-! ## Strict circular pigeonhole bound -/

/-! A discrete strict form of the circular pigeonhole bound. The
nondivisibility hypothesis rules out the exactly equally spaced case. -/

namespace LonelyRunner.GridPigeonhole

theorem small_multiple (N q A : ℤ) (hN : 2 ≤ N) (hq : 0 < q) (hn : ¬ N ∣ q) :
    ∃ v p : ℤ, 1 ≤ v ∧ v < N ∧ N*|A*v-q*p| < q := by
  let b := q/N
  have hb : 0 ≤ b := Int.ediv_nonneg hq.le (by omega)
  have hr0 := Int.emod_nonneg q (show N ≠ 0 by omega)
  have hrN := Int.emod_lt_of_pos q (show 0 < N by omega)
  have hrem : q%N ≠ 0 := fun h => hn (Int.dvd_of_emod_eq_zero h)
  have hdiv : q%N + N*b = q := Int.emod_add_mul_ediv q N
  have hgap : N*b < q := by omega
  have hbq : b < q := by nlinarith [mul_nonneg (show 0 ≤ N-1 by omega) hb]
  have hmore : q < N*(b+1) := by linarith
  let P := Fin N.toNat × Fin (b+1).toNat
  let cell (x : P) : ℤ := A*(x.1.val:ℤ)+(x.2.val:ℤ)
  let f (x : P) : Fin q.toNat :=
    ⟨((cell x)%q).toNat, by have := Int.emod_lt_of_pos (cell x) hq; omega⟩
  have hc : Fintype.card (Fin q.toNat) < Fintype.card P := by
    simp only [P,Fintype.card_prod,Fintype.card_fin]
    have hh : (q.toNat:ℤ) < (N.toNat:ℤ)*((b+1).toNat:ℤ) := by
      simpa only [Int.toNat_of_nonneg hq.le,Int.toNat_of_nonneg (show 0 ≤ N by omega),
        Int.toNat_of_nonneg (show 0 ≤ b+1 by omega)] using hmore
    exact_mod_cast hh
  obtain ⟨x,y,hxy,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hmod : cell x ≡ cell y [ZMOD q] := by
    have he := congrArg Fin.val heq
    change ((cell x)%q).toNat = ((cell y)%q).toNat at he
    have := Int.emod_nonneg (cell x) hq.ne'
    have := Int.emod_nonneg (cell y) hq.ne'
    exact (by omega : (cell x)%q = (cell y)%q)
  obtain ⟨p,hp⟩ := hmod.dvd
  let i := (x.1.val:ℤ)
  let j := (y.1.val:ℤ)
  let r := (x.2.val:ℤ)
  let s := (y.2.val:ℤ)
  have hx₁ : 0 ≤ i ∧ i < N := by dsimp [i]; have := x.1.isLt; omega
  have hy₁ : 0 ≤ j ∧ j < N := by dsimp [j]; have := y.1.isLt; omega
  have hx₂ : 0 ≤ r ∧ r ≤ b := by dsimp [r]; have := x.2.isLt; omega
  have hy₂ : 0 ≤ s ∧ s ≤ b := by dsimp [s]; have := y.2.isLt; omega
  change A*j+s-(A*i+r)=q*p at hp
  have hij : j ≠ i := by
    intro h
    rw [h] at hp
    have hd : q ∣ s-r := ⟨p,by linarith⟩
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    apply hxy
    apply Prod.ext
    · apply Fin.ext
      dsimp [j,i] at h
      omega
    · apply Fin.ext
      dsimp [s,r] at hzero
      omega
  have herr : |r-s| ≤ b := abs_le.mpr ⟨by omega,by omega⟩
  have hstrict : N*|r-s| < q :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left herr (by omega)) hgap
  by_cases h : i < j
  · refine ⟨j-i,p,by omega,by omega,?_⟩
    rw [show A*(j-i)-q*p = r-s by linarith]
    exact hstrict
  · refine ⟨i-j,-p,by omega,by omega,?_⟩
    rw [show A*(i-j)-q*(-p) = -(r-s) by linarith,abs_neg]
    exact hstrict

end LonelyRunner.GridPigeonhole

/-! ## Terminal arithmetic contradiction -/

namespace LonelyRunner.HalfIntegerTerminal

theorem impossible (s q w d u z : ℤ) (hs : 30 ≤ s) (h30 : 30 ∣ s)
    (hq : q ≤ 4*s+5) (hw : 2 ≤ w) (hu : w*u = s*z+1 ∨ w*u = s*z-1)
    (hd : 1 ≤ d) (hsize : (s+2)*(d*w) ≤ 2*q) (hcong : s ∣ q-d*w) : False := by
  have hprod : d*w ≤ 7 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 8 ≤ d*w by omega) (show 0 ≤ s+2 by omega)
    linarith
  have hwle : w ≤ d*w := by nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ w by omega)]
  by_cases h7 : w = 7
  · have he : d*w = 7 := by omega
    obtain ⟨k,hk⟩ := hcong
    rw [he] at hk hsize
    have hkle : k ≤ 3 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left (show 4 ≤ k by omega) (show 0 ≤ s by omega)
      linarith
    have := mul_le_mul_of_nonneg_left hkle (show 0 ≤ s by omega)
    linarith
  · obtain ⟨k,hk⟩ := h30
    have hz : s*z=30*(k*z) := by rw [hk]; ring
    rw [hz] at hu
    have : w ≤ 6 := by omega
    interval_cases w <;> omega

end LonelyRunner.HalfIntegerTerminal

/-! ## Obstruction on odd grids -/

namespace LonelyRunner.HalfIntegerObstruction

private theorem primitive (s q A p : ℤ) (hs : 3 ≤ s)
    (hcore : ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|)
    (hsmall : (s+2)*|A*s-q*p| < q) : (Int.gcd p s : ℤ) = 1 := by
  let g : ℤ := Int.gcd p s
  have hg0 : 0 ≤ g := Int.natCast_nonneg _
  obtain ⟨p',hp'⟩ : g ∣ p := Int.gcd_dvd_left _ _
  obtain ⟨v,hv⟩ : g ∣ s := Int.gcd_dvd_right _ _
  change g = 1
  by_contra hne
  have hg : 2 ≤ g := by
    have : g ≠ 0 := by intro hz; simp [hz] at hv; omega
    omega
  have hvpos : 0 < v := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos hg0 hneg
    omega
  have hvlt : v < s := by nlinarith [mul_nonneg (show 0 ≤ g-2 by omega) hvpos.le]
  have ht := hcore v (by omega) (by omega) (by omega) p'
  have ident : A*s-q*p = g*(A*v-q*p') := by rw [hv,hp']; ring
  rw [ident, abs_mul, abs_of_nonneg hg0] at hsmall
  have habs := abs_nonneg (A*v-q*p')
  have hspos : 0 ≤ s+2 := by omega
  have hgabs : |A*v-q*p'| ≤ g*|A*v-q*p'| := by
    nlinarith [mul_nonneg (show 0 ≤ g-1 by omega) habs]
  exact (not_lt_of_ge (ht.trans (mul_le_mul_of_nonneg_left hgabs hspos))) hsmall

/-- An orientation in which the small signed residue is nonnegative. -/
private theorem oriented_certificate (s q A p : ℤ) (hs : 3 ≤ s) (hnd : ¬s ∣ q)
    (hcore : ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|)
    (hsmall : (s+2)*|A*s-q*p| < q) (horient : 0 ≤ A*s-q*p) :
    ∃ w d u z : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ w*u = s*z+1 ∧ 1 ≤ d ∧
      (s+2)*d < q ∧ (s+2)*(d*w) ≤ 2*q ∧ s ∣ q-d*w := by
  let e := A*s-q*p
  have hprim := primitive s q A p hs hcore hsmall
  have hbez := Int.gcd_eq_gcd_ab p s
  rw [hprim] at hbez
  let u := Int.gcdA p s
  let v := Int.gcdB p s
  change 1 = p*u+s*v at hbez
  let k := (-u-2)/s
  let w := (-u-2)%s+2
  have hw : 2 ≤ w := by have := Int.emod_nonneg (-u-2) (show s ≠ 0 by omega); dsimp [w]; omega
  have hws : w ≤ s+1 := by have := Int.emod_lt_of_pos (-u-2) (show 0 < s by omega); dsimp [w]; omega
  have hwform : w = -u-s*k := by
    dsimp [w,k]
    have := Int.emod_add_mul_ediv (-u-2) s
    omega
  let z := v-p*k
  have hwunit : w*p = s*z-1 := by dsimp [z]; rw [hwform]; nlinarith only [hbez]
  have hwne : w ≠ s := by
    intro bad
    have baddiv : s ∣ (1:ℤ) := ⟨z-p,by rw [bad] at hwunit; nlinarith only [hwunit]⟩
    have := Int.le_of_dvd (show 0 < (1:ℤ) by decide) baddiv
    omega
  have hgood := hcore w (by omega) hws hwne z
  have hid : s*(A*w-q*z) = e*w-q := by
    dsimp [e]
    nlinarith only [congrArg (q * ·) hwunit]
  have hprod : e*w < q := by
    rw [abs_of_nonneg horient] at hsmall
    have h := mul_le_mul_of_nonneg_left (show w ≤ s+2 by omega) horient
    dsimp [e]
    nlinarith only [h,hsmall]
  have hneg : A*w-q*z < 0 := by
    by_contra! hz
    have := mul_nonneg (show 0 ≤ s by omega) hz
    omega
  rw [abs_of_neg hneg] at hgood
  have hcong : s ∣ q-e*w := ⟨-(A*w-q*z),by nlinarith only [hid]⟩
  have he : 1 ≤ e := by
    by_contra! h
    have hz : e=0 := by dsimp [e] at *; omega
    rw [hz,zero_mul,sub_zero] at hcong
    exact hnd hcong
  have hsize := mul_le_mul_of_nonneg_left hgood (show 0 ≤ s by omega)
  have herange : (s+2)*e < q := by simpa only [e, abs_of_nonneg horient] using hsmall
  refine ⟨w,e,-p,-z,hw,hws,by nlinarith only [hwunit],he,herange,?_,hcong⟩
  nlinarith only [hsize, congrArg ((s+2)* ·) hid]

private theorem signed_certificate (s q A p : ℤ) (hs : 3 ≤ s)
    (hnd : ¬s ∣ q)
    (hcore : ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|)
    (hsmall : (s+2)*|A*s-q*p| < q) :
    ∃ w d u z : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ w*u = s*z+1 ∧ 1 ≤ d ∧
      (s+2)*d < q ∧ (s+2)*(d*w) ≤ 2*q ∧ s ∣ q-d*w := by
  by_cases h : 0 ≤ A*s-q*p
  · exact oriented_certificate s q A p hs hnd hcore hsmall h
  · have neg_core (v : ℤ) (hv : 1 ≤ v) (hvs : v ≤ s+1) (hne : v ≠ s) (z : ℤ) :
        q ≤ (s+2)*|(-A)*v-q*z| := by
      rw [show (-A)*v-q*z = -(A*v-q*(-z)) by ring, abs_neg]
      exact hcore v hv hvs hne (-z)
    have neg_id : (-A)*s-q*(-p) = -(A*s-q*p) := by ring
    apply oriented_certificate s q (-A) (-p) hs hnd neg_core _ _
    · rwa [neg_id,abs_neg]
    · rw [neg_id]; omega

/-- Every grid clearing the integer core produces a small nonzero
residue e and a unit w in the specified range with e*w congruent to q, unless s or s+2 divides the denominator. -/
theorem nondividing_grid_necessary (s q A : ℤ) (hs : 3 ≤ s)
    (hq : 0 < q) (hns : ¬s ∣ q) (hnd : ¬(s+2) ∣ q)
    (hcore : ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|) :
    ∃ w e : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ Int.gcd w s = 1 ∧ 1 ≤ e ∧
      (s+2)*e < q ∧ s ∣ q-e*w ∧ (s+2)*e*w ≤ 2*q := by
  obtain ⟨v,p,hv₁,hv₂,hsmall⟩ :=
    LonelyRunner.GridPigeonhole.small_multiple (s+2) q A (by omega) hq hnd
  have hv : v = s := by
    by_contra h
    exact (not_lt_of_ge (hcore v hv₁ (by omega) h p)) hsmall
  subst v
  obtain ⟨w,e,u,z,hw,hws,hu,he,hesmall,hsize,hcong⟩ :=
    signed_certificate s q A p hs hns hcore hsmall
  refine ⟨w,e,hw,hws,?_,he,hesmall,hcong,by simpa only [mul_assoc] using hsize⟩
  have hg : (Int.gcd w s : ℤ) ∣ w*u-s*z := dvd_sub
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left w s) u)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right w s) z)
  rw [show w*u-s*z=1 by omega] at hg
  have hle := Int.le_of_dvd (show (0:ℤ) < 1 by decide) hg
  have hne : Int.gcd w s ≠ 0 := by
    intro hz
    simp [hz] at hg
  omega

/-- Every odd grid clearing the integer core produces a small nonzero
residue e and a unit w in the specified range with e*w congruent to q. -/
theorem odd_grid_necessary (s q A : ℤ) (hs : 3 ≤ s)
    (heven : 2 ∣ s) (hq : 0 < q) (hodd : ¬2 ∣ q)
    (hcore : ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|) :
    ∃ w e : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ Int.gcd w s = 1 ∧ 1 ≤ e ∧
      (s+2)*e < q ∧ s ∣ q-e*w ∧ (s+2)*e*w ≤ 2*q := by
  exact nondividing_grid_necessary s q A hs hq (fun h => hodd (heven.trans h))
    (fun h => hodd ((dvd_add heven (dvd_refl 2)).trans h)) hcore

#print axioms nondividing_grid_necessary
#print axioms odd_grid_necessary

/-- On an odd grid of denominator at most 4s+5, the small residue of the
deleted speed forces failure on a retained speed whenever 30 divides s. -/
theorem impossible (s q A p : ℤ) (hs : 30 ≤ s) (h30 : 30 ∣ s)
    (_hq : 0 < q) (hcap : q ≤ 4*s+5) (hodd : ¬2 ∣ q)
    (hcore : ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|)
    (hsmall : (s+2)*|A*s-q*p| < q) : False := by
  have heven : 2 ∣ s := (show (2:ℤ) ∣ 30 by decide).trans h30
  obtain ⟨w,d,u,z,hw,_,hu,hd,_,hsize,hcong⟩ :=
    signed_certificate s q A p (by omega) (fun hd => hodd (heven.trans hd)) hcore hsmall
  exact LonelyRunner.HalfIntegerTerminal.impossible s q w d u z hs h30 hcap hw
    (Or.inl hu) hd hsize hcong

end LonelyRunner.HalfIntegerObstruction

/-! ## Constructing a successful grid -/

namespace LonelyRunner.HalfIntegerConverse

/-- On the normalized grid A/q, the circle clearance for speed v is at
least 1/(s+2) exactly when this scaled inequality holds for every z. -/
def CoreGrid (s q A : ℤ) : Prop :=
  ∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, q ≤ (s+2)*|A*v-q*z|

theorem multiple_within_range {s n j : ℤ} (hs : 0 < s) (h : n = s*j)
    (hlo : -s < n) (hhi : n < s) : n = 0 := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hs.le
    linarith
  · simp [hj] at h
    exact h
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hs.le
    linarith

private theorem near_fraction {s q w k c p : ℤ} (hs : 8 ≤ s)
    (hw : 2 ≤ w ∧ w < s) (hqs : s+1 < q) (hq : q = k*s+w)
    (hinv : s*c = p*w+1) (hmargin : (s+2)*w ≤ 2*q) :
    CoreGrid s q (k*p+c) := by
  intro v hv hvs hne z
  let D := (k*p+c)*v-q*z
  let d := p*v-s*z
  have hA : s*(k*p+c) = q*p+1 := by rw [hq]; linarith only [hinv]
  have hD : s*D = q*d+v := by
    dsimp [D,d]
    linear_combination v * hA
  have hdv : v+w*d = s*(c*v-w*z) := by
    dsimp [d]
    linear_combination -v * hinv
  change q ≤ (s+2)*|D|
  have bound (h : q ≤ s*|D|) : q ≤ (s+2)*|D| := by
    nlinarith [abs_nonneg D]
  by_cases hdpos : 1 ≤ d
  · apply bound
    have h := mul_le_mul_of_nonneg_left hdpos (show 0 ≤ q by omega)
    have ha := mul_le_mul_of_nonneg_left (le_abs_self D) (show 0 ≤ s by omega)
    linarith
  by_cases hdneg : d ≤ -2
  · apply bound
    have h := mul_le_mul_of_nonneg_left hdneg (show 0 ≤ q by omega)
    have ha := mul_le_mul_of_nonneg_left (neg_le_abs D) (show 0 ≤ s by omega)
    linarith
  by_cases hd0 : d = 0
  · rw [hd0] at hdv
    simp only [mul_zero, add_zero] at hdv
    have : v-s = s*(c*v-w*z-1) := by linear_combination hdv
    have := multiple_within_range (by omega : 0 < s) this (by omega) (by omega)
    omega
  · have hd : d = -1 := by omega
    rw [hd] at hdv hD
    have hsub : v-w = s*(c*v-w*z) := by linarith only [hdv]
    have := multiple_within_range (by omega : 0 < s) hsub (by omega) (by omega)
    have hvw : v=w := by omega
    rw [hvw] at hD
    have he : s*((s+2)*(-D)-q) = 2*q-(s+2)*w := by
      linear_combination -(s+2)*hD
    have hn : 0 ≤ (s+2)*(-D)-q := by
      by_contra! h
      have := mul_neg_of_pos_of_neg (by omega : 0 < s) h
      linarith only [he, this, hmargin]
    have ha := mul_le_mul_of_nonneg_left (neg_le_abs D) (show 0 ≤ s+2 by omega)
    linarith

private theorem odd_case (s : ℤ) (hs : 3 < s) (ho : s % 2 = 1) :
    CoreGrid s (3*(s+2)) 6 := by
  intro v hv hvs _ z
  have h : 2*v-(s+2)*z ≠ 0 := by
    intro hz
    by_cases h₀ : z ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s+2 by omega) h₀
      omega
    by_cases h₂ : 2 ≤ z
    · have := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ s+2 by omega)
      linarith
    have h₁ : z=1 := by omega
    rw [h₁, mul_one] at hz
    omega
  have ha : 1 ≤ |2*v-(s+2)*z| := by
    have := abs_pos.mpr h
    omega
  rw [show 6*v-3*(s+2)*z = 3*(2*v-(s+2)*z) by ring, abs_mul]
  have := mul_le_mul_of_nonneg_left ha (show 0 ≤ s+2 by omega)
  norm_num
  nlinarith

/-- Except when s is divisible by 30, one pair containing the fastest
speed s+3/2 achieves the target on its normalized integer grid. -/
theorem success (s : ℤ) (hs : 8 ≤ s) (h30 : ¬ 30 ∣ s) :
    ∃ b A : ℤ, 1 ≤ b ∧ b ≤ s+1 ∧ b ≠ s ∧ CoreGrid s (2*s+3+2*b) A := by
  by_cases hev : s % 2 = 0
  · by_cases h3 : s % 3 = 0
    · have h5 : s % 5 ≠ 0 := by omega
      have hr := Int.emod_lt_of_pos s (by decide : (0:ℤ)<5)
      have hl := Int.emod_nonneg s (by decide : (5:ℤ)≠0)
      obtain ⟨c,p,hcp⟩ : ∃ c p : ℤ, s*c=p*5+1 := by
        interval_cases h : s%5
        all_goals first | omega | exact ⟨1,s/5,by omega⟩
                        | exact ⟨3,(3*s)/5,by omega⟩
                        | exact ⟨2,(2*s)/5,by omega⟩
                        | exact ⟨4,(4*s)/5,by omega⟩
      refine ⟨s+1,4*p+c,by omega,by omega,by omega,?_⟩
      exact near_fraction (w:=5) hs (by omega) (by omega) (by ring) hcp (by omega)
    · have hr := Int.emod_lt_of_pos s (by decide : (0:ℤ)<3)
      have hl := Int.emod_nonneg s (by decide : (3:ℤ)≠0)
      obtain ⟨c,p,hcp⟩ : ∃ c p : ℤ, s*c=p*3+1 := by
        interval_cases h : s%3
        all_goals first | omega | exact ⟨1,s/3,by omega⟩ | exact ⟨2,(2*s)/3,by omega⟩
      refine ⟨s/2,3*p+c,by omega,by omega,by omega,?_⟩
      exact near_fraction (w:=3) hs (by omega) (by omega) (by omega) hcp (by omega)
  · have ho : s % 2 = 1 := by omega
    refine ⟨(s+3)/2,6,by omega,by omega,by omega,?_⟩
    rw [show 2*s+3+2*((s+3)/2) = 3*(s+2) by omega]
    exact odd_case s (by omega) ho

/-- The remaining six slow-core sizes have explicit normalized witnesses. -/
theorem success_from_two (s : ℤ) (hs : 2 ≤ s) (h30 : ¬ 30 ∣ s) :
    ∃ b A : ℤ, 1 ≤ b ∧ b ≤ s+1 ∧ b ≠ s ∧ CoreGrid s (2*s+3+2*b) A := by
  by_cases h : 8 ≤ s
  · exact success s h h30
  · have : s ≤ 7 := by omega
    interval_cases s
    · refine ⟨1,4,by decide,by decide,by decide,?_⟩
      intro v hl hh hn z
      interval_cases v <;> rw [abs_eq_max_neg, max_def] <;> split <;> omega
    · refine ⟨1,4,by decide,by decide,by decide,?_⟩
      intro v hl hh hn z
      interval_cases v <;> rw [abs_eq_max_neg, max_def] <;> split <;> omega
    · refine ⟨2,4,by decide,by decide,by decide,?_⟩
      intro v hl hh hn z
      interval_cases v <;> rw [abs_eq_max_neg, max_def] <;> split <;> omega
    · refine ⟨1,6,by decide,by decide,by decide,?_⟩
      intro v hl hh hn z
      interval_cases v <;> rw [abs_eq_max_neg, max_def] <;> split <;> omega
    · refine ⟨4,4,by decide,by decide,by decide,?_⟩
      intro v hl hh hn z
      interval_cases v <;> rw [abs_eq_max_neg, max_def] <;> split <;> omega
    · refine ⟨2,6,by decide,by decide,by decide,?_⟩
      intro v hl hh hn z
      interval_cases v <;> rw [abs_eq_max_neg, max_def] <;> split <;> omega

end LonelyRunner.HalfIntegerConverse

/-! ## Equivalence with actual fastest-pair times -/

namespace LonelyRunner.HalfIntegerGrid

/-- Integer speeds from 1 through s+1, omitting s. -/
def retained (s v : ℤ) : Prop := 1 ≤ v ∧ v ≤ s+1 ∧ v ≠ s

/-- The numerator for the integer-speed conditions ranges over all residues
modulo an odd denominator. The fastest speed itself has the same clearance as its partner. -/
def modularWitness (s : ℤ) : Prop :=
  ∃ b A : ℤ, retained s b ∧ ∀ v : ℤ, retained s v →
    ∀ z : ℤ, let q := 2*s+3+2*b
      q ≤ (s+2)*|A*v-q*z|

def fastestPairWorks (s : ℤ) : Prop :=
  ∃ b k : ℤ, retained s b ∧ 0 ≤ k ∧
    let V := (s : ℝ)+3/2
    let t := (k : ℝ)/(V+b)
    0 ≤ t ∧
    (∀ v : ℤ, retained s v → ∀ z : ℤ, 1/((s : ℝ)+2) ≤ |t*v-z|) ∧
    ∀ z : ℤ, 1/((s : ℝ)+2) ≤ |t*V-z|

theorem ratio_clear (N q A v : ℤ) (hn : 0 < N) (hq : 0 < q) :
    (∀ z : ℤ, q ≤ N*|A*v-q*z|) ↔
    (∀ z : ℤ, 1/(N : ℝ) ≤ |((A : ℝ)/q)*v-z|) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he (z : ℤ) : ((A : ℝ)/q)*v-z = ((A*v-q*z : ℤ) : ℝ)/q := by
    push_cast
    field_simp
  constructor
  · intro h z
    rw [he, abs_div, abs_of_pos hq', div_le_div_iff₀ hn' hq', one_mul, mul_comm]
    exact_mod_cast h z
  · intro h z
    specialize h z
    rw [he, abs_div, abs_of_pos hq', div_le_div_iff₀ hn' hq', one_mul, mul_comm] at h
    exact_mod_cast h

private theorem pair_time (s b k : ℤ) (hs : 3 ≤ s) (hb : retained s b) :
    (k : ℝ)/((s : ℝ)+3/2+b) = ((2*k : ℤ) : ℝ)/(2*s+3+2*b : ℤ) := by
  have hb1 := hb.1
  have hq : (0 : ℝ) < 2*(s : ℝ)+3+2*b := by exact_mod_cast (show 0 < 2*s+3+2*b by omega)
  have hd : (0 : ℝ) < (s : ℝ)+3/2+b := by linarith
  push_cast
  field_simp

/-- Equivalence between the modular calculation and an actual nonnegative
pair-grid time that clears every retained runner and the fastest runner. -/
theorem normalized_iff (s : ℤ) (hs : 3 ≤ s) :
    modularWitness s ↔ fastestPairWorks s := by
  constructor
  · rintro ⟨b,A,hb,hA⟩
    let q := 2*s+3+2*b
    have hb1 := hb.1
    have hq : 0 < q := by dsimp [q]; omega
    let r := A%q
    let k := r*(s+b+2)
    have hr : 0 ≤ r := Int.emod_nonneg _ hq.ne'
    have hk : 0 ≤ k := mul_nonneg hr (by omega)
    have hd : (0 : ℝ) < (s : ℝ)+3/2+b := by
      have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      positivity
    have ha : r+q*(A/q)=A := Int.emod_add_mul_ediv _ _
    have hkA : 2*k = A+q*(r-A/q) := by
      calc
        2*k = r+q*r := by dsimp [k,q]; ring
        _ = A+q*(r-A/q) := by linarith only [ha, mul_sub q r (A/q)]
    have core (v : ℤ) (hv : retained s v) (z : ℤ) :
        1/((s : ℝ)+2) ≤ |((k : ℝ)/((s : ℝ)+3/2+b))*v-z| := by
      rw [pair_time s b k hs hb]
      have lift (z' : ℤ) : q ≤ (s+2)*|(2*k)*v-q*z'| := by
        have shift : (2*k)*v-q*z'=A*v-q*(z'-(r-A/q)*v) := by rw [hkA]; ring
        rw [shift]
        exact hA v hv _
      simpa [q] using (ratio_clear (s+2) q (2*k) v (by omega) hq).mp lift z
    refine ⟨b,k,hb,hk,div_nonneg (by exact_mod_cast hk) hd.le,core,?_⟩
    intro z
    let t := (k : ℝ)/((s : ℝ)+3/2+b)
    have hsum : t*((s : ℝ)+3/2+b)=k := div_mul_cancel₀ _ hd.ne'
    have opposite : t*((s : ℝ)+3/2)-z = -(t*b-((k-z : ℤ):ℝ)) := by
      push_cast
      linarith only [hsum, mul_add t ((s : ℝ)+3/2) b]
    change 1/((s : ℝ)+2) ≤ |t*((s : ℝ)+3/2)-z|
    rw [opposite, abs_neg]
    exact core b hb (k-z)
  · rintro ⟨b,k,hb,_,_,hcore,_⟩
    have hb1 := hb.1
    refine ⟨b,2*k,hb,?_⟩
    intro v hv
    apply (ratio_clear (s+2) (2*s+3+2*b) (2*k) v (by omega) (by omega)).mpr
    intro z
    have h := hcore v hv z
    rw [pair_time s b k hs hb] at h
    simpa using h

end LonelyRunner.HalfIntegerGrid

/-! ## Classification -/

namespace LonelyRunner.HalfIntegerGrid

private theorem no_modular_witness (s : ℤ) (hs : 3 ≤ s) (h30 : 30 ∣ s) :
    ¬ modularWitness s := by
  rintro ⟨b, A, hb, hgood⟩
  obtain ⟨hb₁, hb₂, _⟩ := hb
  let q := 2*s+3+2*b
  have hs₃₀ : 30 ≤ s := Int.le_of_dvd (by omega) h30
  have hq : 0 < q := by dsimp [q]; omega
  have hodd : ¬ (2 : ℤ) ∣ q := by dsimp [q]; omega
  have heven : (2 : ℤ) ∣ s+2 := by
    obtain ⟨k, hk⟩ := h30
    exact ⟨15*k+1, by omega⟩
  have hn : ¬ (s+2) ∣ q := fun h => hodd (dvd_trans heven h)
  obtain ⟨v, p, hv₁, hv₂, hsmall⟩ :=
    LonelyRunner.GridPigeonhole.small_multiple (s+2) q A (by omega) hq hn
  have hv : v = s := by
    by_contra h
    exact (not_lt_of_ge (hgood v ⟨hv₁, by omega, h⟩ p)) hsmall
  subst v
  exact LonelyRunner.HalfIntegerObstruction.impossible s q A p hs₃₀ h30 hq
    (by dsimp [q]; omega) hodd (fun v h₁ h₂ h₃ => hgood v ⟨h₁, h₂, h₃⟩) hsmall

/-- For the relative speeds 1,...,s−1,s+1,s+3/2, every actual fastest-pair
time misses the target 1/(s+2) exactly when 30 divides s. -/
theorem all_fastest_fail_iff (s : ℤ) (hs : 3 ≤ s) :
    ¬ fastestPairWorks s ↔ 30 ∣ s := by
  constructor
  · intro h
    by_contra h30
    obtain ⟨b, A, hb₁, hb₂, hb₃, hcore⟩ :=
      LonelyRunner.HalfIntegerConverse.success_from_two s (by omega) h30
    apply h ((normalized_iff s hs).mp ?_)
    exact ⟨b, A, ⟨hb₁, hb₂, hb₃⟩, fun v hv => hcore v hv.1 hv.2.1 hv.2.2⟩
  · intro h hworks
    exact no_modular_witness s hs h ((normalized_iff s hs).mpr hworks)

#print axioms all_fastest_fail_iff

end LonelyRunner.HalfIntegerGrid
