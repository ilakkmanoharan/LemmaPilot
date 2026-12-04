import Mathlib.Algebra.Order.Round
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LonelyRunner.GridPigeonhole

/-- Every open real interval contains a fraction with positive denominator
congruent to 1 modulo N, including when the interval crosses zero. -/
theorem nondividing_denominator (N : ℤ) (hN : 2 ≤ N) (L R : ℝ) (hLR : L < R) :
    ∃ A q : ℤ, 0 < q ∧ ¬ N ∣ q ∧ L < (A : ℝ)/q ∧ (A : ℝ)/q < R := by
  have hw : 0 < R-L := sub_pos.mpr hLR
  obtain ⟨k, hk⟩ := exists_nat_gt (1/(R-L))
  have hk' : 1 < (k:ℝ)*(R-L) := (div_lt_iff₀ hw).mp hk
  let q : ℤ := N*k+1
  have hkpos : 0 ≤ (k:ℤ) := by exact_mod_cast k.zero_le
  have hkq : (k:ℤ) ≤ q := by
    dsimp [q]
    nlinarith [mul_nonneg (show 0 ≤ N-1 by omega) hkpos]
  have hq : 0<q := by dsimp [q]; nlinarith [mul_nonneg (show 0 ≤ N by omega) hkpos]
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hn : ¬N ∣ q := by
    intro h
    have hone : N ∣ (1:ℤ) := (dvd_add_right (dvd_mul_right N (k:ℤ))).mp h
    have := Int.le_of_dvd (show (0:ℤ)<1 by decide) hone
    omega
  have hwq : 1 < (q:ℝ)*(R-L) := hk'.trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkq) hw.le)
  let A : ℤ := ⌊L*q⌋+1
  refine ⟨A,q,hq,hn,(lt_div_iff₀ hq').mpr ?_,(div_lt_iff₀ hq').mpr ?_⟩
  · dsimp [A]
    push_cast
    exact Int.lt_floor_add_one _
  · have hfl := Int.floor_le (L*(q:ℝ))
    dsimp [A]
    push_cast
    nlinarith

#print axioms nondividing_denominator

end LonelyRunner.GridPigeonhole

namespace LonelyRunner.IntegerReplacement

/-- An explicit rational strict witness for an integer replacement V=ms.
The core consists of the integers 1,...,s−1 and s+1. -/
theorem unit_strict_witness (s m w : ℤ) (hs : 3 ≤ s) (hm : 2 ≤ m)
    (hw : 2 ≤ w) (hws : w ≤ s+1) (hwm : w < 2*m) (hg : Int.gcd w s=1) :
    ∃ a : ℤ, 0 ≤ a ∧
      let q := (s+2)*m-1
      let t := (a:ℝ)/s+1/((s:ℝ)*q)
      0 < t ∧
      (∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, 1/((s:ℝ)+2) < |v*t-z|) ∧
      ∀ z : ℤ, 1/((s:ℝ)+2) < |((m*s:ℤ):ℝ)*t-z| := by
  let u := Int.gcdA w s
  let c₀ := Int.gcdB w s
  have hbez : 1=w*u+s*c₀ := by
    have := Int.gcd_eq_gcd_ab w s
    rwa [hg] at this
  let a := (-u)%s
  have ha : 0 ≤ a := Int.emod_nonneg _ (by omega)
  let k := (-u)/s
  have hk : a+s*k = -u := Int.emod_add_mul_ediv _ _
  let c := c₀-k*w
  have hc : s*c = a*w+1 := by
    dsimp [c]
    linear_combination -hbez - w*hk
  let q := (s+2)*m-1
  have hq : s+1 < q := by
    have := mul_le_mul_of_nonneg_left hm (by omega : 0≤s+2)
    dsimp [q]; linarith
  have hmw : (s+2)*w<2*q := by
    have := mul_le_mul_of_nonneg_left (show w≤2*m-1 by omega) (by omega : 0≤s+2)
    dsimp [q]; linarith
  have hsr : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hqr : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hNr : (0:ℝ)<s+2 := by linarith
  let t := (a:ℝ)/s+1/((s:ℝ)*q)
  change ∃ a' : ℤ, 0 ≤ a' ∧ _
  refine ⟨a,ha,?_,?_,?_⟩
  · change 0<t
    dsimp [t]
    positivity
  · intro v hvl hvu hne z
    let d := a*v-s*z
    let b := q*d+v
    have hid : v+w*d=s*(c*v-w*z) := by
      dsimp [d]
      linear_combination -v*hc
    have narrow (x : ℤ) (hd : s∣x) (hl : -s<x) (hh : x<s) : x=0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    have hprod : s*q < (s+2)*|b| := by
      by_cases hp : 1≤d
      · have h := mul_le_mul_of_nonneg_left hp (by omega : 0≤q)
        have hqb : q ≤ b := by dsimp [b]; linarith
        have ha' := mul_le_mul_of_nonneg_left (hqb.trans (le_abs_self b)) (by omega : 0≤s+2)
        nlinarith
      by_cases hn : d≤ -2
      · have h := mul_le_mul_of_nonneg_left hn (by omega : 0≤q)
        have hqb : q ≤ -b := by dsimp [b]; linarith
        have ha' := mul_le_mul_of_nonneg_left (hqb.trans (neg_le_abs b)) (by omega : 0≤s+2)
        nlinarith
      by_cases h0 : d=0
      · rw [h0] at hid
        have hd : s∣v-s := ⟨c*v-w*z-1, by linarith only [hid]⟩
        exact (hne (by have := narrow (v-s) hd (by omega) (by omega); omega)).elim
      · have h₁ : d = -1 := by omega
        rw [h₁] at hid
        have hd : s∣v-w := ⟨c*v-w*z, by linarith only [hid]⟩
        have hvw : v ≤ w := by
          by_contra! bad
          have := narrow (v-w) hd (by omega) (by omega)
          omega
        have h := mul_le_mul_of_nonneg_left hvw (by omega : 0≤s+2)
        have hval : b= -q+v := by dsimp [b]; rw [h₁]; ring
        have hab := mul_le_mul_of_nonneg_left (neg_le_abs b) (by omega : 0≤s+2)
        rw [hval] at hab ⊢
        nlinarith only [hab,h,hmw]
    change 1/((s:ℝ)+2) < |(v:ℝ)*t-z|
    have hval : (v:ℝ)*t-z=(b:ℝ)/((s:ℝ)*q) := by
      dsimp [t,b,d]
      push_cast
      field_simp
      ring
    rw [hval, abs_div, abs_of_pos (mul_pos hsr hqr),
      div_lt_div_iff₀ hNr (mul_pos hsr hqr), one_mul, mul_comm |(b:ℝ)|]
    exact_mod_cast hprod
  · intro z
    change 1/((s:ℝ)+2) < |((m*s:ℤ):ℝ)*t-z|
    have hphase : ((m*s:ℤ):ℝ)*t-z = (m:ℝ)/q+((m*a-z:ℤ):ℝ) := by
      dsimp [t]
      push_cast
      field_simp
      ring
    rw [hphase]
    have hlo : 1/((s:ℝ)+2)<(m:ℝ)/q := by
      apply (div_lt_div_iff₀ hNr hqr).mpr
      exact_mod_cast (show 1*q < m*(s+2) by dsimp [q]; nlinarith)
    have hhi : (m:ℝ)/q < 1/2 := by
      apply (div_lt_div_iff₀ hqr (by norm_num)).mpr
      have := mul_le_mul_of_nonneg_right (show 5≤s+2 by omega) (show 0≤m by omega)
      exact_mod_cast (show m*2<1*q by dsimp [q]; nlinarith)
    by_cases hz : 0≤m*a-z
    · have hr : (0:ℝ) ≤ (m*a-z:ℤ) := by exact_mod_cast hz
      linarith [le_abs_self ((m:ℝ)/q+((m*a-z:ℤ):ℝ))]
    · have hr : ((m*a-z:ℤ):ℝ) ≤ -1 := by exact_mod_cast (show m*a-z≤ -1 by omega)
      linarith [neg_le_abs ((m:ℝ)/q+((m*a-z:ℤ):ℝ))]

#print axioms unit_strict_witness


/-- Strict clearance at a time for the integer replacement V=ms. -/
def strictAt (s m : ℤ) (t : ℝ) : Prop :=
  (∀ v : ℤ, 1 ≤ v → v ≤ s+1 → v ≠ s → ∀ z : ℤ, 1/((s:ℝ)+2) < |v*t-z|) ∧
  ∀ z : ℤ, 1/((s:ℝ)+2) < |((m*s:ℤ):ℝ)*t-z|

private theorem oriented_unit (s m a : ℤ) (t : ℝ) (hs : 3 ≤ s) (hm : 2 ≤ m)
    (hg : strictAt s m t) (he₀ : 0 ≤ (s:ℝ)*t-a)
    (hes : (s:ℝ)*t-a ≤ 1/((s:ℝ)+2)) :
    ∃ w : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ w < 2*m ∧ Int.gcd w s = 1 := by
  let e := (s:ℝ)*t-a
  let δ := (1:ℝ)/((s:ℝ)+2)
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have hδ : (0:ℝ)<δ := by dsimp [δ]; positivity
  have hN : ((s:ℝ)+2)*δ=1 := by dsimp [δ]; field_simp
  have hprimitive : (Int.gcd a s : ℤ) = 1 := by
    let g : ℤ := Int.gcd a s
    have hg₀ : 0 ≤ g := Int.natCast_nonneg _
    obtain ⟨p,hp⟩ : g ∣ a := Int.gcd_dvd_left _ _
    obtain ⟨v,hv⟩ : g ∣ s := Int.gcd_dvd_right _ _
    change g=1
    by_contra hne
    have hg' : 2≤g := by
      have : g ≠ 0 := by intro hz; simp [hz] at hv; omega
      omega
    have hv₀ : 0 < v := by
      by_contra! bad
      have := mul_nonpos_of_nonneg_of_nonpos hg₀ bad
      omega
    have hvlt : v<s := by nlinarith [mul_nonneg (show 0≤g-2 by omega) hv₀.le]
    have hc := hg.1 v (by omega) (by omega) (by omega) p
    have hid : e=(g:ℝ)*((v:ℝ)*t-p) := by dsimp [e]; rw [hv,hp]; push_cast; ring
    have heg : |e|≤δ := by rw [abs_of_nonneg he₀]; exact hes
    rw [hid,abs_mul,abs_of_nonneg (by exact_mod_cast hg₀ : (0:ℝ)≤g)] at heg
    have hmult := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1≤g by omega) : (1:ℝ)≤g) (abs_nonneg ((v:ℝ)*t-p))
    change δ < _ at hc
    linarith
  have bz := Int.gcd_eq_gcd_ab a s
  rw [hprimitive] at bz
  let u := Int.gcdA a s
  let v := Int.gcdB a s
  change 1=a*u+s*v at bz
  let k := (-u-2)/s
  let w := (-u-2)%s+2
  have hw : 2≤w := by have := Int.emod_nonneg (-u-2) (show s≠0 by omega); dsimp [w]; omega
  have hws : w≤s+1 := by have := Int.emod_lt_of_pos (-u-2) (show 0<s by omega); dsimp [w]; omega
  have hwform : w= -u-s*k := by
    dsimp [w,k]
    have := Int.emod_add_mul_ediv (-u-2) s
    omega
  let z := v-a*k
  have hwu : w*a=s*z-1 := by dsimp [z]; rw [hwform]; nlinarith only [bz]
  have hco : Int.gcd w s=1 := by
    have hd : (Int.gcd w s : ℤ) ∣ s*z-w*a :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_right w s) z)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_left w s) a)
    rw [show s*z-w*a=1 by omega] at hd
    have hh := Int.le_of_dvd (show (0:ℤ)<1 by decide) hd
    have hn : Int.gcd w s ≠ 0 := by intro bad; simp [bad] at hd
    omega
  have hwne : w ≠ s := by
    intro hw'
    subst w
    have hdiv : s ∣ (1:ℤ) := ⟨z-a,by rw [hw'] at hwu; nlinarith only [hwu]⟩
    have := Int.le_of_dvd (show (0:ℤ)<1 by decide) hdiv
    omega
  have hwu' : (w:ℝ)*a=s*(z:ℝ)-1 := by exact_mod_cast hwu
  have hid : (s:ℝ)*((w:ℝ)*t-z)=(w:ℝ)*e-1 := by dsimp [e]; nlinarith only [hwu']
  have hwsr : (w:ℝ)≤s+1 := by exact_mod_cast hws
  have hew : (w:ℝ)*e < 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hes (by exact_mod_cast (show 0≤w by omega) : (0:ℝ)≤w)
    change (w:ℝ)*e≤w*δ at h₁
    have h₂ := mul_le_mul_of_nonneg_right hwsr hδ.le
    nlinarith only [h₁,h₂,hN,hδ]
  have hn : (w:ℝ)*t-z<0 := by
    by_contra! hk
    have := mul_nonneg hs'.le hk
    linarith only [this,hid,hew]
  have hc := hg.1 w (by omega) hws hwne z
  rw [abs_of_neg hn] at hc
  change δ < _ at hc
  have hmul := mul_lt_mul_of_pos_left hc hs'
  have hfast := hg.2 (m*a)
  have hf : ((m*s:ℤ):ℝ)*t-((m*a:ℤ):ℝ)=(m:ℝ)*e := by dsimp [e]; push_cast; ring
  rw [hf,abs_of_nonneg (mul_nonneg (by exact_mod_cast (show 0≤m by omega)) he₀)] at hfast
  change δ < _ at hfast
  refine ⟨w,hw,hws,?_,hco⟩
  by_contra! bad
  have hbad : 2*(m:ℝ) ≤ w := by exact_mod_cast bad
  have := mul_le_mul_of_nonneg_right hbad he₀
  change 2*(m:ℝ)*e ≤ (w:ℝ)*e at this
  nlinarith only [hmul,hid,hN,hfast,this]

/-- Sharp converse for an arbitrary real strict witness. -/
theorem strict_iff_small_unit (s m : ℤ) (hs : 3 ≤ s) (hm : 2 ≤ m) :
    (∃ t : ℝ, 0<t ∧ strictAt s m t) ↔
      ∃ w : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ w < 2*m ∧ Int.gcd w s = 1 := by
  constructor
  · rintro ⟨t,_,h⟩
    let n := (s+1).toNat
    have hn : (n:ℤ)=s+1 := Int.toNat_of_nonneg (by omega)
    obtain ⟨a,v,hv₁,hv₂,hsmall⟩ := Real.exists_int_int_abs_mul_sub_le t (by omega : 0<n)
    have hcast : (n:ℝ)+1=s+2 := by exact_mod_cast (by omega : (n:ℤ)+1=s+2)
    rw [hcast] at hsmall
    have hvs : v=s := by
      by_contra hne
      exact (not_lt_of_ge hsmall) (h.1 v (by omega) (by omega) hne a)
    subst v
    by_cases ho : 0≤(s:ℝ)*t-a
    · rw [abs_of_nonneg ho] at hsmall
      exact oriented_unit s m a t hs hm h ho hsmall
    · have hneg : strictAt s m (-t) := by
        constructor
        · intro v h₁ h₂ h₃ z
          rw [show (v:ℝ)*(-t)-z= -((v:ℝ)*t-((-z:ℤ):ℝ)) by push_cast; ring,abs_neg]
          exact h.1 v h₁ h₂ h₃ (-z)
        · intro z
          rw [show ((m*s:ℤ):ℝ)*(-t)-z= -(((m*s:ℤ):ℝ)*t-((-z:ℤ):ℝ)) by push_cast; ring,abs_neg]
          exact h.2 (-z)
      have hh : (s:ℝ)*(-t)-((-a:ℤ):ℝ)= -((s:ℝ)*t-a) := by push_cast; ring
      rw [abs_of_neg (lt_of_not_ge ho)] at hsmall
      exact oriented_unit s m (-a) (-t) hs hm hneg (by rw [hh]; linarith) (by rwa [hh])
  · rintro ⟨w,hw,hws,hwm,hg⟩
    obtain ⟨a,_,ht,hS,hV⟩ := unit_strict_witness s m w hs hm hw hws hwm hg
    exact ⟨_,ht,hS,hV⟩

#print axioms strict_iff_small_unit


private theorem one_open (v : ℤ) (t δ : ℝ) (h : ∀ z : ℤ, δ< |(v:ℝ)*t-z|) :
    ∃ ε : ℝ, 0<ε ∧ ∀ u : ℝ, |t-u|≤ε → ∀ z : ℤ, δ< |(v:ℝ)*u-z| := by
  let d := |(v:ℝ)*t-round ((v:ℝ)*t)|-δ
  have hd : 0<d := sub_pos.mpr (h _)
  let ε := d/(|(v:ℝ)|+1)
  have hp : 0< |(v:ℝ)|+1 := by positivity
  have hε : 0<ε := div_pos hd hp
  have he : ε*(|(v:ℝ)|+1)=d := div_mul_cancel₀ _ hp.ne'
  refine ⟨ε,hε,?_⟩
  intro u hu z
  have hmove := mul_le_mul_of_nonneg_left hu (abs_nonneg (v:ℝ))
  have hmin := round_le ((v:ℝ)*t) z
  have htri : |(v:ℝ)*t-z| ≤ |(v:ℝ)| * |t-u|+|(v:ℝ)*u-z| := by
    calc
      _ = |(v:ℝ)*(t-u)+((v:ℝ)*u-z)| := by congr 1; ring
      _ ≤ _ := by simpa only [abs_mul] using (abs_add_le ((v:ℝ)*(t-u)) ((v:ℝ)*u-z))
  dsimp [d] at he
  nlinarith only [hmove,hmin,htri,he,hε]

private theorem finite_open (S : Finset ℤ) (t δ : ℝ)
    (h : ∀ v ∈ S, ∀ z : ℤ, δ< |(v:ℝ)*t-z|) :
    ∃ ε : ℝ, 0<ε ∧ ∀ u : ℝ, |t-u|≤ε → ∀ v ∈ S, ∀ z : ℤ, δ< |(v:ℝ)*u-z| := by
  induction S using Finset.induction with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a S _ ih =>
    obtain ⟨ε,hε,hS⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    obtain ⟨η,hη,ha⟩ := one_open a t δ (h a (Finset.mem_insert_self _ _))
    refine ⟨min ε η,lt_min hε hη,?_⟩
    intro u hu v hv
    rcases Finset.mem_insert.mp hv with rfl | hs
    · exact ha u (le_trans hu (min_le_right _ _))
    · exact hS u (le_trans hu (min_le_left _ _)) v hs

noncomputable def speeds (s V : ℤ) : Finset ℤ := insert V ((Finset.Icc 1 (s+1)).erase s)

private theorem strict_iff_speeds (s m : ℤ) (t : ℝ) :
    strictAt s m t ↔ ∀ v ∈ speeds s (m*s), ∀ z : ℤ, 1/((s:ℝ)+2)< |(v:ℝ)*t-z| := by
  simp only [speeds,Finset.mem_insert,Finset.mem_erase,Finset.mem_Icc]
  constructor
  · rintro ⟨hc,hf⟩ v (rfl | ⟨hne,hl,hr⟩)
    · exact hf
    · exact hc v hl hr hne
  · intro h
    exact ⟨fun v hl hr hne => h v (Or.inr ⟨hne,hl,hr⟩),h _ (Or.inl rfl)⟩

/-- A genuine closed interval of nonnegative times, including both endpoints. -/
def intervalFor (s V : ℤ) : Prop :=
  ∃ L R : ℝ, 0≤L ∧ L<R ∧ ∀ t ∈ Set.Icc L R, ∀ v ∈ speeds s V, ∀ z : ℤ,
    1/((s:ℝ)+2) ≤ |(v:ℝ)*t-z|

theorem interval_iff_small_unit (s m : ℤ) (hs : 3≤s) (hm : 2≤m) :
    intervalFor s (m*s) ↔ ∃ w : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ w < 2*m ∧ Int.gcd w s=1 := by
  rw [←strict_iff_small_unit s m hs hm]
  constructor
  · rintro ⟨L,R,hL,hLR,hgood⟩
    obtain ⟨A,q,hq,hnd,h₁,h₂⟩ :=
      LonelyRunner.GridPigeonhole.nondividing_denominator (s+2) (by omega) L R hLR
    have hsr : (0:ℝ)<s+2 := by exact_mod_cast (show 0<s+2 by omega)
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    refine ⟨(A:ℝ)/q,hL.trans_lt h₁,(strict_iff_speeds s m _).mpr ?_⟩
    intro v hv z
    have hweak := hgood _ ⟨h₁.le,h₂.le⟩ v hv z
    apply lt_of_le_of_ne hweak
    intro heq
    have hid : (v:ℝ)*((A:ℝ)/q)-z=((v*A-q*z:ℤ):ℝ)/q := by push_cast; field_simp
    rw [hid,abs_div,abs_of_pos hqr] at heq
    have hmul := (div_eq_div_iff hsr.ne' hqr.ne').mp heq
    have hh : q=(s+2)*|v*A-q*z| := by
      apply Int.cast_inj (α:=ℝ) |>.mp
      push_cast
      push_cast at hmul
      linarith
    exact hnd ⟨_,hh⟩
  · rintro ⟨t,ht,hstrict⟩
    obtain ⟨ε,hε,hopen⟩ := finite_open _ _ _ ((strict_iff_speeds s m t).mp hstrict)
    refine ⟨t,t+ε,ht.le,by linarith,?_⟩
    intro u hu v hv z
    exact (hopen u (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) v hv z).le

#print axioms interval_iff_small_unit


private theorem nonmultiple_window (s V : ℤ) (hs : 3≤s) (hnd : ¬s∣V) :
    intervalFor s V := by
  let t := (1:ℝ)/s
  have hs' : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have ht : 0<t := one_div_pos.mpr hs'
  have hslack : 1/((s:ℝ)+2)<1/(s:ℝ) := one_div_lt_one_div_of_lt hs' (by linarith)
  have hc (v : ℤ) (hv : v ∈ speeds s V) (z : ℤ) : 1/((s:ℝ)+2)< |(v:ℝ)*t-z| := by
    have hd : ¬s∣v := by
      rcases Finset.mem_insert.mp hv with h | h
      · exact h ▸ hnd
      · have hh := Finset.mem_erase.mp h
        have hv' := Finset.mem_Icc.mp hh.2
        intro bad
        have hd' := dvd_sub bad (dvd_refl s)
        have h₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by omega)
        exact hh.1 (by omega)
    have hne : v-s*z ≠ 0 := fun h => hd ⟨z,by omega⟩
    have hl : 1≤ |v-s*z| := by have := abs_pos.mpr hne; omega
    have hl' : (1:ℝ) ≤ |(v:ℝ)-s*z| := by exact_mod_cast hl
    have he : (v:ℝ)*t-z=((v:ℝ)-s*z)/s := by dsimp [t]; field_simp
    rw [he,abs_div,abs_of_pos hs']
    exact hslack.trans_le (div_le_div_of_nonneg_right hl' hs'.le)
  obtain ⟨ε,hε,hopen⟩ := finite_open _ _ _ hc
  refine ⟨t,t+ε,ht.le,by linarith,?_⟩
  intro u hu v hv z
  exact (hopen u (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) v hv z).le

/-- Complete positive-window classification for integer fastest speeds V>s+1. -/
theorem integer_window_iff (s V : ℤ) (hs : 3≤s) (hV : s+1<V) :
    intervalFor s V ↔ ¬s∣V ∨
      ∃ w : ℤ, 2 ≤ w ∧ w ≤ s+1 ∧ w < 2*(V/s) ∧ Int.gcd w s=1 := by
  by_cases h : s∣V
  · obtain ⟨m,hm⟩ := h
    have hdiv : V/s=m := by rw [hm,Int.mul_ediv_cancel_left _ (show s≠0 by omega)]
    have hm₀ : 2≤m := by
      by_contra! hbad
      have := mul_le_mul_of_nonneg_left (show m≤1 by omega) (show 0≤s by omega)
      linarith
    rw [or_iff_right (not_not_intro (show s∣V from ⟨m,hm⟩)),hdiv,hm,mul_comm s m]
    exact interval_iff_small_unit s m hs hm₀
  · exact ⟨fun _ => Or.inl h, fun _ => nonmultiple_window s V hs h⟩

#print axioms integer_window_iff

end LonelyRunner.IntegerReplacement
