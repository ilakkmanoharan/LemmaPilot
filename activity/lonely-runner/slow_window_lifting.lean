import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LonelyRunner.ThinLayers

def Clears (δ t : ℝ) (v : ℤ) : Prop := ∀ z : ℤ, δ ≤ |t*v-z|


private theorem lift_index_of_label (p : ℕ) (hp : 0 < p)
    (w : ℤ) (hw : Int.gcd (p:ℤ) w = 1) (j l : Fin p) (a b : ℤ)
    (h : w*j.val-p*a=w*l.val-p*b) : j=l := by
  have heq : w*((j.val:ℤ)-l.val)=(p:ℤ)*(a-b) := by linarith only [h]

  have hd := Int.dvd_of_dvd_mul_right_of_gcd_one
    (show (p:ℤ) ∣ w*((j.val:ℤ)-l.val) from ⟨a-b,heq⟩) hw
  obtain ⟨e,he⟩ := hd
  have he₀ : e=0 := by
    have jh := j.isLt
    have lh := l.isLt
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have := mul_le_mul_of_nonneg_left (show e≤ -1 by omega) (show (0:ℤ)≤p by omega)
      omega
    · have := mul_le_mul_of_nonneg_left (show 1≤e by omega) (show (0:ℤ)≤p by omega)
      omega
  rw [he₀,mul_zero] at he
  exact Fin.ext (by omega)


/-- Every failing digit has an integer label inside one interval of
length b, and thus has a slot between 0 and b-1. -/
private theorem bad_lift_slot (p b : ℕ) (hp : 0<p) (δ t : ℝ)
    (hr : 2*(p:ℝ)*δ ≤ b) (w : ℤ) (j : Fin p) (a : ℤ)
    (ha : |((t+j.val)/p)*w-a| < δ) :
    ∃ i : Fin b, w*(j.val:ℤ)-p*a=⌊-(t*w)-(p:ℝ)*δ⌋+1+i.val := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  let E := w*(j.val:ℤ)-p*a
  let x := -(t*w)-(p:ℝ)*δ
  have hei : ((t+j.val)/p*w-a)*(p:ℝ)=t*w+(E:ℝ) := by
    dsimp [E]
    push_cast
    field_simp
    ring
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  have hl := mul_lt_mul_of_pos_right ha₁ hp'
  have hh := mul_lt_mul_of_pos_right ha₂ hp'
  rw [hei] at hl hh
  have h₁ : (⌊x⌋:ℝ)<(E:ℝ) := lt_of_le_of_lt (Int.floor_le x) (by dsimp [x]; linarith)
  have h₂ : (E:ℝ)<(⌊x⌋:ℝ)+1+b := by
    have hf := Int.lt_floor_add_one x
    dsimp [x] at *
    linarith
  have h₃ : ⌊x⌋ < E := by exact_mod_cast h₁
  have h₄ : E < ⌊x⌋+1+b := by exact_mod_cast h₂
  exact ⟨⟨(E-⌊x⌋-1).toNat,by omega⟩,by change E=⌊x⌋+1+((E-⌊x⌋-1).toNat:ℤ); omega⟩

/-- If 2pδ ≤ b, each coprime speed excludes at most b digits,
so fewer than p speed-slot pairs leave at least one good lift. -/
theorem lift_slots {ι κ : Type*} [Fintype ι] (p b : ℕ) (hp : 0 < p) (δ t : ℝ)
    (hr : 2*(p:ℝ)*δ ≤ b) (u : κ → ℤ) (w : ι → ℤ)
    (hu : ∀ i, Clears δ t (u i)) (hw : ∀ i, Int.gcd (p:ℤ) (w i) = 1)
    (hn : Fintype.card ι * b < p) :
    ∃ j : Fin p, let T := (t+j.val)/(p:ℝ)
      (∀ i, Clears δ T ((p:ℤ)*u i)) ∧ ∀ i, Clears δ T (w i) := by
  classical
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hex : ∃ j : Fin p, ∀ i, Clears δ ((t+j.val)/(p:ℝ)) (w i) := by
    by_contra! hn'
    simp only [Clears, not_forall, not_le] at hn'
    choose f z hf using hn'
    choose s hs using fun j => bad_lift_slot p b hp δ t hr (w (f j)) j (z j) (hf j)
    let label (j : Fin p) := (f j,s j)
    obtain ⟨j,l,hjl,hl⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simpa using hn)
    have he : f j=f l := congrArg Prod.fst hl
    have hei : s j=s l := congrArg Prod.snd hl
    have h₁ := hs j
    rw [he,hei] at h₁
    exact hjl (lift_index_of_label p hp (w (f l)) (hw _) j l _ _ (h₁.trans (hs l).symm))
  obtain ⟨j,hj⟩ := hex
  refine ⟨j,?_,hj⟩
  intro i z
  have he : ((t+j.val)/(p:ℝ))*((p:ℤ)*u i)-z = t*u i-((z-(j.val:ℤ)*u i:ℤ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [Int.cast_mul,he]
  exact hu i _

/-- Starting at any seed, adding at most H base-p digits gives a time
with clearance at least b/(2p) for every listed speed. -/
theorem slots_from_seed (p b H : ℕ) (hp : 0 < p) (x : ℝ) (W : ℕ → Finset ℤ)
    (hn : ∀ n < H, (W n).card * b < p)
    (hw : ∀ n < H, ∀ w ∈ W n, Int.gcd (p:ℤ) w = 1) :
    ∃ k : ℕ, k < p^H ∧ ∀ n < H, ∀ w ∈ W n,
      Clears ((b:ℝ)/(2*(p:ℝ))) ((x+k)/(p:ℝ)^H) ((p:ℤ)^n*w) := by
  classical
  induction H generalizing W with
  | zero => exact ⟨0,by simp,by intro n h; omega⟩
  | succ H ih =>
    let δ := (b:ℝ)/(2*(p:ℝ))
    have hp' : (0:ℝ)<p := by exact_mod_cast hp
    have hr : 2*(p:ℝ)*δ ≤ b := by dsimp [δ]; rw [mul_div_cancel₀ (b:ℝ) (by positivity)]
    let tail (n : ℕ) := W (n+1)
    obtain ⟨a,ha,hall⟩ := ih tail (fun n h => hn (n+1) (by omega))
      (fun n h => hw (n+1) (by omega))
    let t := (x+a)/(p:ℝ)^H
    let U := {v : ℤ // ∃ n < H, ∃ w ∈ W (n+1), v=(p:ℤ)^n*w}
    have hU (i : U) : Clears δ t i.val := by
      obtain ⟨n,hn,w,hw,heq⟩ := i.property
      rw [heq]
      exact hall n hn w hw
    obtain ⟨j,hhigh,hlow⟩ := lift_slots p b hp δ t hr (fun i : U => i.val)
      (fun i : ↥(W 0) => i.val) hU (fun i => hw 0 (by omega) i.val i.property)
      (by simpa using hn 0 (by omega))
    let k := a+j.val*p^H
    have hk : k < p^(H+1) := by
      calc
        k < (j.val+1)*p^H := by dsimp [k]; rw [Nat.add_mul,one_mul]; omega
        _ ≤ p*p^H := Nat.mul_le_mul_right _ j.isLt
        _ = _ := (pow_succ' p H).symm
    have hid : (x+(k:ℝ))/(p:ℝ)^(H+1)=(t+j.val)/(p:ℝ) := by
      dsimp [k,t]
      push_cast
      rw [pow_succ]
      field_simp
      ring
    refine ⟨k,hk,?_⟩
    rw [hid]
    intro n h w hw
    cases n with
    | zero => simpa only [pow_zero,one_mul] using hlow ⟨w,hw⟩
    | succ n =>
      have h := hhigh ⟨(p:ℤ)^n*w,n,by omega,w,hw,rfl⟩
      simpa only [pow_succ',mul_assoc] using h

/-- Starting at any seed, adding at most H base-p digits gives a time
with clearance at least b/(2p) for every listed speed. -/
theorem slot_layers (p b H : ℕ) (hp : 0 < p) (W : ℕ → Finset ℤ)
    (hn : ∀ n < H, (W n).card * b < p)
    (hw : ∀ n < H, ∀ w ∈ W n, Int.gcd (p:ℤ) w = 1) :
    ∃ t : ℝ, 0 < t ∧ Irrational t ∧ ∀ n < H, ∀ w ∈ W n, Clears ((b:ℝ)/(2*(p:ℝ))) t ((p:ℤ)^n*w) := by
  obtain ⟨k,_,h⟩ := slots_from_seed p b H hp (Real.sqrt 2) W hn hw
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine ⟨(Real.sqrt 2+k)/(p:ℝ)^H,by positivity,?_,h⟩
  simpa only [Nat.cast_pow] using
    (irrational_sqrt_two.add_natCast k).div_natCast (pow_ne_zero H (by omega : p≠0))

/-- An irrational phase of a nonzero integer speed never attains the
rational boundary. This makes the layer certificate strict even at its
stated endpoint b/(2p). -/
theorem strict_slots_witness (p b H : ℕ) (hp : 1 < p) (W : ℕ → Finset ℤ)
    (hn : ∀ n < H, (W n).card * b < p)
    (hw : ∀ n < H, ∀ w ∈ W n, Int.gcd (p:ℤ) w = 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ n < H, ∀ w ∈ W n, ∀ z : ℤ,
      (b:ℝ)/(2*(p:ℝ)) < |t*((p:ℤ)^n*w : ℤ)-z| := by
  obtain ⟨t,ht,hirr,hgood⟩ := slot_layers p b H (by omega) W hn hw
  refine ⟨t,ht,?_⟩
  intro n h w hmem z
  have hw₀ : w ≠ 0 := by
    intro e
    have g := hw n h w hmem
    rw [e] at g
    exact (show p ≠ 1 by omega) (by simpa using g)
  have hv₀ : (p:ℤ)^n*w ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) hw₀
  have hi := (hirr.mul_intCast hv₀).sub_intCast z
  have hrat : Irrational |t*((p:ℤ)^n*w : ℤ)-z| := by
    by_cases h : 0 ≤ t*((p:ℤ)^n*w : ℤ)-z
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact hi.neg
  apply lt_of_le_of_ne (hgood n h w hmem z)
  intro heq
  apply hrat.ne_rat ((b:ℚ)/(2*(p:ℚ)))
  simpa using heq.symm


/-- Choose D larger than twice the modulus times every speed. Starting
at 1/D gives a rational center whose rescaled clearance exceeds the
threshold by at least one integer unit, including at the endpoint. -/
theorem rational_slot_certificate (p b H : ℕ) (hp : 0 < p) (W : ℕ → Finset ℤ)
    (hn : ∀ n < H, (W n).card * b < p)
    (hw : ∀ n < H, ∀ w ∈ W n, Int.gcd (p:ℤ) w = 1)
    (M : ℤ) (hM : 0 < M)
    (hsize : ∀ n < H, ∀ w ∈ W n, 0 < (p:ℤ)^n*w ∧ (p:ℤ)^n*w ≤ M) :
    let D := 2*(p:ℤ)*M+1
    let q := D*(p:ℤ)^H
    ∃ k : ℕ, k < p^H ∧ ∀ n < H, ∀ w ∈ W n, ∀ z : ℤ,
      (b:ℤ)*q+1 ≤ 2*(p:ℤ)*|(1+D*k)*((p:ℤ)^n*w)-q*z| := by
  let D := 2*(p:ℤ)*M+1
  let q := D*(p:ℤ)^H
  have hp₀ : 0 < (p:ℤ) := by omega
  have hD : 0<D := by dsimp [D]; positivity
  have hq : 0<q := mul_pos hD (pow_pos hp₀ _)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  obtain ⟨k,hk,hgood⟩ := slots_from_seed p b H hp (1/(D:ℝ)) W hn hw
  refine ⟨k,hk,?_⟩
  intro n hn w hw z
  let v := (p:ℤ)^n*w
  let A := 1+D*(k:ℤ)
  let E := A*v-q*z
  change (b:ℤ)*q+1 ≤ 2*(p:ℤ)*|E|
  have h₁ := hgood n hn w hw z
  have heq : ((1/(D:ℝ)+k)/(p:ℝ)^H)*(v:ℝ)-z = (E:ℝ)/q := by
    dsimp [E,A,q]
    push_cast
    field_simp
  change (b:ℝ)/(2*(p:ℝ)) ≤ |((1/(D:ℝ)+k)/(p:ℝ)^H)*(v:ℝ)-z| at h₁
  rw [heq,abs_div,abs_of_pos hq',div_le_div_iff₀ (by positivity) hq'] at h₁
  have hweak : (b:ℤ)*q ≤ 2*(p:ℤ)*|E| := by
    rw [mul_comm |(E:ℝ)|] at h₁
    exact_mod_cast h₁
  suffices (b:ℤ)*q ≠ 2*(p:ℤ)*|E| by omega
  intro e
  have hdq : D ∣ (b:ℤ)*q := ⟨(b:ℤ)*(p:ℤ)^H,by dsimp [q]; ring⟩
  have hde : D ∣ 2*(p:ℤ)*E := by
    by_cases h : 0 ≤ E
    · rw [abs_of_nonneg h] at e
      rwa [←e]
    · rw [abs_of_neg (lt_of_not_ge h),mul_neg] at e
      rw [show 2*(p:ℤ)*E = -((b:ℤ)*q) by omega]
      exact dvd_neg.mpr hdq
  have he : 2*(p:ℤ)*E = 2*(p:ℤ)*v + D*(2*p*((k:ℤ)*v-(p:ℤ)^H*z)) := by
    dsimp [E,A,q]; ring
  rw [he] at hde
  have hdiv : D ∣ 2*(p:ℤ)*v := (dvd_add_left (dvd_mul_right D _)).mp hde
  obtain ⟨hv,hle⟩ := hsize n hn w hw
  have hpos := mul_pos (show 0<2*(p:ℤ) by omega) hv
  have hsmall := mul_le_mul_of_nonneg_left hle (show 0≤2*(p:ℤ) by omega)
  have := Int.le_of_dvd hpos hdiv
  dsimp [D,v] at *
  omega


/-- Integer clearance by one unit certifies the whole closed interval of
radius 1/(2pqM) about A/q for every positive speed at most M. -/
theorem interval_of_slot_certificate (p b q M A v : ℤ) (hp : 0<p)
    (hq : 0<q) (hM : 0<M) (hv : 0<v) (hvM : v≤M)
    (h : ∀ z : ℤ, b*q+1 ≤ 2*p*|A*v-q*z|) :
    let T := (A:ℝ)/q
    let r := 1/(2*(p:ℝ)*q*M)
    ∀ t : ℝ, |t-T| ≤ r → Clears ((b:ℝ)/(2*(p:ℝ))) t v := by
  let T := (A:ℝ)/q
  let r := 1/(2*(p:ℝ)*q*M)
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hvM' : (v:ℝ)≤M := by exact_mod_cast hvM
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change ∀ t : ℝ, |t - T| ≤ r → Clears ((b:ℝ)/(2*(p:ℝ))) t v
  intro t ht z
  have hi : (b:ℝ)*q+1 ≤ 2*(p:ℝ)*|((A*v-q*z:ℤ):ℝ)| := by exact_mod_cast h z
  have he : (T*(v:ℝ)-z) = ((A*v-q*z:ℤ):ℝ)/q := by
    dsimp [T]
    push_cast
    field_simp
  have hcenter : (b:ℝ)/(2*(p:ℝ)) + r*M ≤ |T*(v:ℝ)-z| := by
    rw [he,abs_div,abs_of_pos hq',le_div_iff₀ hq']
    apply le_of_mul_le_mul_left _ (show 0<2*(p:ℝ) by positivity)
    have hc : 2*(p:ℝ)*(((b:ℝ)/(2*(p:ℝ))+r*M)*q) = b*q+1 := by
      dsimp [r]
      field_simp
    rw [hc]
    exact hi
  have hmove : |T-t| * |(v:ℝ)| ≤ r*(M:ℝ) := by
    rw [abs_sub_comm,abs_of_pos hv']
    exact mul_le_mul ht hvM' (by positivity) hr
  have htri : |T*(v:ℝ)-z| ≤ |T-t| * |(v:ℝ)| + |t*v-z| := by
    calc
      _ = |(T-t)*v+(t*v-z)| := by congr 1; ring
      _ ≤ _ := by simpa only [abs_mul] using abs_add_le ((T-t)*v) (t*v-z)
  linarith

#print axioms lift_slots
#print axioms slots_from_seed
#print axioms strict_slots_witness
#print axioms rational_slot_certificate
#print axioms interval_of_slot_certificate

/-- The two-slot theorem at p=7 certifies six speeds for which every
rational denominator from one through eight has an integer phase. -/
theorem two_slot_six_speeds :
    ∃ t : ℝ, 0<t ∧ ∀ v ∈ ({1,7,120,840,841,5887} : Finset ℤ), ∀ z : ℤ,
      1/7 < |t*v-z| := by
  let U : Finset ℤ := {1,120,841}
  have hu : ∀ w ∈ U, Int.gcd (7:ℤ) w = 1 := by
    decide
  have hc : U.card * 2 < 7 := by decide
  obtain ⟨t,ht,h⟩ := strict_slots_witness 7 2 2 (by decide) (fun _ => U)
    (fun _ _ => hc) (fun _ _ => hu)
  have h₀ (w : ℤ) (hw : w ∈ U) := h 0 (by decide) w hw
  have h₁ (w : ℤ) (hw : w ∈ U) := h 1 (by decide) w hw
  refine ⟨t,ht,?_⟩
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · convert h₀ 1 (by decide) using 1
    norm_num
  · convert h₁ 1 (by decide) using 1
    norm_num
  · convert h₀ 120 (by decide) using 1
    norm_num
  · convert h₁ 120 (by decide) using 1
    norm_num
  · convert h₀ 841 (by decide) using 1
    norm_num
  · convert h₁ 841 (by decide) using 1
    norm_num

/-- All small denominators hit an integer phase, and the coprime speeds
alone fill the zeroth layer for each eligible one-slot modulus. -/
theorem two_slot_six_speeds_obstructions :
    let V : Finset ℤ := {1,7,120,840,841,5887}
    (∀ d : Fin 9, 2 ≤ d.val → ∃ v ∈ V, (d.val:ℤ) ∣ v) ∧
    (∀ s : Fin 5, 2 ≤ s.val → s.val ≤ (V.filter (fun v => Int.gcd (s.val:ℤ) v=1)).card) := by
  decide

#print axioms two_slot_six_speeds
#print axioms two_slot_six_speeds_obstructions

end LonelyRunner.ThinLayers

namespace LonelyRunner.SmallCore

/-- On the denominator N*M+1 grid, the slow core cannot block every numerator
once every speed divides M, M is at least the core size and twice that size is
less than N. The numerator-distance bound is uniform in the integer translates. -/
theorem grid {ι : Type*} [Fintype ι] (v : ι → ℕ) (N M : ℕ)
    (hM : Fintype.card ι ≤ M) (hN : 2*Fintype.card ι < N)
    (hv : ∀ i, v i ∣ M) :
    ∃ a : Fin (N*M+1), ∀ i (z : ℤ),
      (M:ℤ) < |(a.val:ℤ)*(v i)-(N*M+1:ℕ)*z| := by
  classical
  let Q := N*M+1
  have hcard : Fintype.card (ι × Fin (2*M+1)) < Fintype.card (Fin Q) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    dsimp [Q]
    have h := Nat.mul_le_mul_right M (show 2*Fintype.card ι+1 ≤ N by omega)
    nlinarith
  by_contra! h
  choose f zz hbad using h
  let E (a : Fin Q) : ℤ := (a.val:ℤ)*(v (f a))-(Q:ℤ)*zz a
  have hE (a : Fin Q) : -(M:ℤ) ≤ E a ∧ E a ≤ M := abs_le.mp (hbad a)
  let code (a : Fin Q) : Fin (2*M+1) :=
    ⟨(E a+M).toNat,by have := hE a; omega⟩
  let g (a : Fin Q) := (f a,code a)
  obtain ⟨a,b,hab,hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hf : f a = f b := congrArg Prod.fst hg
  have hc : (code a).val = (code b).val := congrArg (fun p => p.2.val) hg
  have he : E a = E b := by
    change (E a+M).toNat = (E b+M).toNat at hc
    have := hE a
    have := hE b
    omega
  dsimp only [E] at he
  rw [hf] at he
  obtain ⟨c,hc'⟩ := hv (f b)
  have hv' : (M:ℤ) = (v (f b):ℤ)*c := by exact_mod_cast hc'
  have hQ' : (Q:ℤ) = N*M+1 := by simp [Q]
  have hd : (Q:ℤ) ∣ (a.val:ℤ)-b.val := by
    refine ⟨(a.val:ℤ)-b.val-(N:ℤ)*c*(zz a-zz b),?_⟩
    linear_combination -(N:ℤ)*c*he - ((a.val:ℤ)-b.val)*(hQ') -
      ((a.val:ℤ)-b.val)*(N:ℤ)*hv'
  have hQpos : 0 < (Q:ℤ) := by dsimp [Q]; positivity
  obtain ⟨d,hd⟩ := hd
  have ha := a.isLt
  have hb := b.isLt
  have hd0 : d=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hQpos.le
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hQpos.le
      omega
  rw [hd0,mul_zero] at hd
  exact hab (Fin.ext (by omega))

/-- For any m positive integer speeds with 2m<N there is a time at which
all distances are strictly greater than 1/N. -/
theorem exists_strict {ι : Type*} [Fintype ι] (v : ι → ℕ) (hv : ∀ i, 0 < v i)
    (N : ℕ) (hN : 2*Fintype.card ι < N) (hN₂ : 2 ≤ N) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i (z : ℤ), 1/(N:ℝ) < |t*v i-z| := by
  classical
  let P := ∏ i, v i
  let M := (Fintype.card ι+1)*P
  let Q := N*M+1
  have hP : 0 < P := Finset.prod_pos (fun i _ => hv i)
  have hM : Fintype.card ι ≤ M := by dsimp [M]; nlinarith
  have hdiv (i : ι) : v i ∣ M :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem v (Finset.mem_univ i)) _
  obtain ⟨a,ha⟩ := grid v N M hM hN hdiv
  have hQr : (0:ℝ) < Q := by dsimp [Q]; positivity
  have hNr : (0:ℝ) < N := by positivity
  refine ⟨(a.val:ℝ)/Q,by positivity,?_⟩
  intro i z
  have hg : (M:ℝ)+1 ≤ |(a.val:ℝ)*(v i)-(Q:ℝ)*z| := by
    exact_mod_cast (show (M:ℤ)+1 ≤ |(a.val:ℤ)*(v i)-(Q:ℤ)*z| from Int.add_one_le_iff.mpr (ha i z))
  have hrep : (a.val:ℝ)/Q*(v i)-z = ((a.val:ℝ)*(v i)-(Q:ℝ)*z)/Q := by field_simp
  rw [hrep,abs_div,abs_of_pos hQr]
  apply (div_lt_div_iff₀ hNr hQr).mpr
  have h := mul_le_mul_of_nonneg_right hg hNr.le
  have hQr' : (Q:ℝ)=(N:ℝ)*M+1 := by simp [Q]
  have hN₂' : (2:ℝ)≤N := by exact_mod_cast hN₂
  nlinarith

/-- A time of strict clearance for finitely many speeds gives a whole
right-hand interval of strict clearance. -/
theorem strict_window {ι : Type*} [Fintype ι] (v : ι → ℕ) (δ t : ℝ)
    (h : ∀ i (z : ℤ), δ < |t*v i-z|) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s, t ≤ s → s < t+ε → ∀ i (z : ℤ), δ < |s*v i-z| := by
  classical
  let gap (i : ι) := |t*v i - round (t*v i)| - δ
  have hgap (i : ι) : 0 < gap i := sub_pos.mpr (h i _)
  let e (i : ι) := gap i / ((v i:ℝ)+1)
  have he (i : ι) : 0 < e i := div_pos (hgap i) (by positivity)
  have hmin (S : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ e i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert x S hx ih =>
      obtain ⟨ε,hε,hε'⟩ := ih
      exact ⟨min (e x) ε, lt_min (he x) hε, by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hε' i hi)⟩
  obtain ⟨ε,hε,hsmall⟩ := hmin Finset.univ
  refine ⟨ε,hε,?_⟩
  intro s hlo hhi i z
  have hstep : s-t < e i := lt_of_lt_of_le (by linarith) (hsmall i (Finset.mem_univ _))
  have hr := (lt_div_iff₀ (show (0:ℝ) < v i + 1 by positivity)).mp hstep
  have ht := round_le (t*v i) z
  have ha := abs_add_le (s*(v i)-z) (-((s-t)*(v i)))
  rw [abs_neg,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (Nat.cast_nonneg _))] at ha
  rw [show s*(v i)-z+-((s-t)*(v i)) = t*v i-z by ring] at ha
  dsimp [gap] at hr
  linarith

/-- The small-core base time can be chosen positive and irrational. -/
theorem exists_irrational_strict {ι : Type*} [Fintype ι] (v : ι → ℕ) (hv : ∀ i, 0 < v i)
    (N : ℕ) (hN : 2*Fintype.card ι < N) (hN₂ : 2 ≤ N) :
    ∃ t : ℝ, 0 < t ∧ Irrational t ∧ ∀ i (z : ℤ), 1/(N:ℝ) < |t*v i-z| := by
  obtain ⟨t,ht,h⟩ := exists_strict v hv N hN hN₂
  obtain ⟨ε,hε,h'⟩ := strict_window v _ t h
  obtain ⟨s,hi,hlo,hhi⟩ := exists_irrational_btwn (show t<t+ε by linarith)
  exact ⟨s,lt_of_le_of_lt ht hlo,hi,h' s hlo.le hhi⟩

#print axioms grid
#print axioms exists_strict
#print axioms strict_window
#print axioms exists_irrational_strict

end LonelyRunner.SmallCore

namespace LonelyRunner.SmallCore

/-- An arbitrary small core at depth H can be combined with thin lower
layers. The two groups may be listed with any finite indexing. -/
theorem core_and_layers {ι : Type*} [Fintype ι] (v : ι → ℕ) (hv : ∀ i, 0 < v i)
    (N p b H : ℕ) (hN₂ : 2 ≤ N) (hN : 2*Fintype.card ι < N) (hp : 1 < p) (hpN : 2*p ≤ b*N)
    (W : ℕ → Finset ℤ) (hn : ∀ n < H, (W n).card * b < p)
    (hw : ∀ n < H, ∀ w ∈ W n, Int.gcd (p:ℤ) w = 1) :
    ∃ t : ℝ, 0 < t ∧ Irrational t ∧
      (∀ i (z : ℤ), 1/(N:ℝ) < |t*((p:ℤ)^H*(v i):ℤ)-z|) ∧
      ∀ n < H, ∀ w ∈ W n, ∀ z : ℤ, 1/(N:ℝ) < |t*((p:ℤ)^n*w:ℤ)-z| := by
  obtain ⟨s,hs,hsirr,hcore⟩ := exists_irrational_strict v hv N hN hN₂
  obtain ⟨j,_,hj⟩ := LonelyRunner.ThinLayers.slots_from_seed p b H (by omega) s W hn hw
  let t := (s+(j:ℝ))/(p:ℝ)^H
  have hp' : (0:ℝ)<p := by exact_mod_cast (show 0 < p by omega)
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have ht : Irrational t := by
    simpa only [t,Nat.cast_pow] using
      (hsirr.add_natCast j).div_natCast (pow_ne_zero H (by omega : p≠0))
  refine ⟨t,by dsimp [t]; positivity,ht,?_,?_⟩
  · intro i z
    have hphase : t*((p:ℤ)^H*(v i):ℤ)-z =
        s*v i - ((z-(j:ℤ)*(v i):ℤ):ℝ) := by
      dsimp [t]
      push_cast
      field_simp
      ring
    rw [hphase]
    exact hcore i _
  · intro n h w hmem z
    have hw₀ : w ≠ 0 := by
      intro e
      have g := hw n h w hmem
      rw [e] at g
      exact (show p ≠ 1 by omega) (by simpa using g)
    have hv₀ : (p:ℤ)^n*w ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) hw₀
    have hi := (ht.mul_intCast hv₀).sub_intCast z
    have hr : Irrational |t*((p:ℤ)^n*w : ℤ)-z| := by
      by_cases h : 0 ≤ t*((p:ℤ)^n*w : ℤ)-z
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        exact hi.neg
    have he : 1/(N:ℝ) ≤ (b:ℝ)/(2*(p:ℝ)) := by
      apply (div_le_div_iff₀ hN' (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast hpN
    apply lt_of_le_of_ne (he.trans (hj n h w hmem z))
    intro hEq
    apply hr.ne_rat (1/(N:ℚ))
    simpa using hEq.symm

#print axioms core_and_layers

end LonelyRunner.SmallCore
