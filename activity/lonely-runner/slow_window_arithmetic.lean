import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace LonelyRunner.SlowWindowArithmetic

/-- The lap occupied by each speed is fixed throughout this interval. -/
def window {ι : Type*} (v : ι → ℤ) (n : ι → ℕ) (N : ℤ) : Set ℝ :=
  {t | ∀ i, (n i:ℝ)+1/N ≤ t*v i ∧ t*v i ≤ (n i:ℝ)+1-1/N}

/-- The width numerator is a nonnegative integer. Its residue modulo
N*gcd(u,v) depends only on the speeds setting the two endpoints. -/
theorem width_numerator {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℤ) (n : ι → ℕ) (N : ℤ) (hN : 3 ≤ N) (hv : ∀ i, 0 < v i)
    (t : ℝ) (ht : t ∈ window v n N) :
    ∃ (i j : ι) (L R : ℝ) (D : ℤ),
      0 < L ∧ L ≤ t ∧ t ≤ R ∧ window v n N = Set.Icc L R ∧
      0 ≤ D ∧ (N:ℝ)*(v i)*(v j)*(R-L)=D ∧
      (Int.gcd (v i) (v j):ℤ) ∣ D ∧
      N*(Int.gcd (v i) (v j):ℤ) ∣ D+v i+v j := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hv' (i : ι) : (0:ℝ) < v i := by exact_mod_cast hv i
  let left (i : ι) := ((n i:ℝ)+1/N)/(v i)
  let right (i : ι) := ((n i:ℝ)+1-1/N)/(v i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image left ⟨Classical.ofNonempty, Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image right ⟨Classical.ofNonempty, Finset.mem_univ _⟩
  have hs : window v n N = Set.Icc (left i) (right j) := by
    ext x
    constructor
    · intro hx
      exact ⟨(div_le_iff₀ (hv' i)).mpr (hx i).1, (le_div_iff₀ (hv' j)).mpr (hx j).2⟩
    · intro hx k
      exact ⟨(div_le_iff₀ (hv' k)).mp ((hi k (Finset.mem_univ _)).trans hx.1),
        (le_div_iff₀ (hv' k)).mp (hx.2.trans (hj k (Finset.mem_univ _)))⟩
  rw [hs] at ht
  let p := v i*((n j:ℤ)+1)-v j*(n i:ℤ)
  let D := N*p-(v i+v j)
  have hg₁ := Int.gcd_dvd_left (v i) (v j)
  have hg₂ := Int.gcd_dvd_right (v i) (v j)
  obtain ⟨r,hr⟩ : (Int.gcd (v i) (v j):ℤ) ∣ p :=
    dvd_sub (dvd_mul_of_dvd_left hg₁ _) (dvd_mul_of_dvd_left hg₂ _)
  have hd : (N:ℝ)*(v i)*(v j)*(right j-left i)=(D:ℝ) := by
    dsimp [D,p,left,right]
    push_cast
    field_simp [ne_of_gt hN', ne_of_gt (hv' i), ne_of_gt (hv' j)]
    ring
  have hd₀ : 0 ≤ (D:ℝ) := hd ▸ mul_nonneg
    (mul_nonneg (mul_nonneg hN'.le (hv' i).le) (hv' j).le)
    (sub_nonneg.mpr (ht.1.trans ht.2))
  have hL : 0 < left i := by
    exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (one_div_pos.mpr hN')) (hv' i)
  refine ⟨i,j,left i,right j,D,hL,ht.1,ht.2,hs,by exact_mod_cast hd₀,hd,
    dvd_sub (dvd_mul_of_dvd_right (show (Int.gcd (v i) (v j):ℤ) ∣ p from ⟨r,hr⟩) _)
      (dvd_add hg₁ hg₂),r,?_⟩
  dsimp [D]
  rw [hr]
  ring

/-- A weak witness either belongs to a closed interval of positive width
(at least 1/(N*lcm(u,v)) for its endpoint speeds) or it is its window's
only point, forcing a divisibility condition on two distinct speeds. -/
theorem positive_or_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℤ) (n : ι → ℕ) (N : ℤ) (hN : 3 ≤ N) (hv : ∀ i, 0 < v i)
    (t : ℝ) (ht : t ∈ window v n N) :
    (∃ (i j : ι) (L R : ℝ), 0 < L ∧ L ≤ t ∧ t ≤ R ∧ L < R ∧
      window v n N = Set.Icc L R ∧
      ((Int.gcd (v i) (v j):ℕ):ℝ)/((N:ℝ)*(v i)*(v j)) ≤ R-L) ∨
    (window v n N = {t} ∧ ∃ i j : ι, v i ≠ v j ∧
      N*(Int.gcd (v i) (v j):ℤ) ∣ v i+v j) := by
  obtain ⟨i,j,L,R,D,hL,hLt,htR,hs,hD,he,hg,hcong⟩ :=
    width_numerator v n N hN hv t ht
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hvi : (0:ℝ) < v i := by exact_mod_cast hv i
  have hvj : (0:ℝ) < v j := by exact_mod_cast hv j
  have hfactor : 0 < (N:ℝ)*(v i)*(v j) := by positivity
  by_cases hzero : D=0
  · subst D
    rw [Int.cast_zero, mul_eq_zero] at he
    have hRL : R=L := sub_eq_zero.mp (he.resolve_left hfactor.ne')
    have heql : L=t := le_antisymm hLt (hRL ▸ htR)
    subst R; subst L
    rw [Set.Icc_self] at hs
    simp only [zero_add] at hcong
    refine Or.inr ⟨hs,i,j,?_,hcong⟩
    intro h
    rw [←h,Int.gcd_self,Int.natCast_natAbs,abs_of_pos (hv i)] at hcong
    have hle := Int.le_of_dvd (by have := hv i; omega : 0<v i+v i) hcong
    have hlo := mul_le_mul_of_nonneg_right hN (hv i).le
    linarith only [hle,hlo,hv i]
  · have hpos : 0<D := lt_of_le_of_ne hD (Ne.symm hzero)
    have hpos' : (0:ℝ)<D := by exact_mod_cast hpos
    have hLR : L<R := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hfactor.le (sub_nonpos.mpr h)
      linarith only [he,hpos',this]
    refine Or.inl ⟨i,j,L,R,hL,hLt,htR,hLR,hs,?_⟩
    apply (div_le_iff₀ hfactor).mpr
    rw [mul_comm,he]
    exact_mod_cast Int.le_of_dvd hpos hg

#print axioms width_numerator
#print axioms positive_or_singleton

/-- A witness for the usual k-speed threshold has a quantitative interval
at the relaxed threshold. n=k+1, so the relaxed threshold is 1/(n+1). -/
theorem interval_from_one_fewer_denominator {ι : Type*}
    (v : ι → ℤ) (n M : ℤ) (hn : 1 ≤ n) (hM : 0 < M)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ M) (t : ℝ) (ht : 0 ≤ t)
    (hclear : ∀ i (z : ℤ), 1/(n:ℝ) ≤ |t*v i-z|) :
    let r := 1/((M:ℝ)*n*(n+1))
    0 < r ∧ ∀ x ∈ Set.Icc t (t+r), 0 ≤ x ∧
      ∀ i (z : ℤ), 1/((n:ℝ)+1) ≤ |x*v i-z| := by
  let r := 1/((M:ℝ)*n*(n+1))
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : (0:ℝ)<n+1 := by linarith
  have hr : 0<r := by dsimp [r]; positivity
  have hgap : r*(M:ℝ) = 1/(n:ℝ)-1/((n:ℝ)+1) := by
    dsimp [r]
    field_simp
    ring
  refine ⟨hr,?_⟩
  intro x hx
  change x ∈ Set.Icc t (t+r) at hx
  refine ⟨ht.trans hx.1,?_⟩
  intro i z
  have hv₀ : (0:ℝ) ≤ v i := by exact_mod_cast (hv i).1
  have hvM : (v i:ℝ) ≤ M := by exact_mod_cast (hv i).2
  have hxt : 0 ≤ x-t := sub_nonneg.mpr hx.1
  have hstep := mul_le_mul (show x-t ≤ r by linarith [hx.2]) hvM hv₀ hr.le
  have htri : |t*v i-z| ≤ (x-t)*v i + |x*v i-z| := by
    calc
      _ = |-(x-t)*(v i:ℝ)+(x*v i-z)| := by congr 1; ring
      _ ≤ |-(x-t)*(v i:ℝ)| + |x*v i-z| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_neg,abs_of_nonneg hxt,abs_of_nonneg hv₀]
  linarith only [hstep,hgap,htri,hclear i z]

#print axioms interval_from_one_fewer_denominator

end LonelyRunner.SlowWindowArithmetic

namespace LonelyRunner.SlowPrimeGrid

/-- For k arbitrary integer speeds avoiding p=2k+3, prime, some a/p
has all distances >=2/p, strictly larger than 1/(k+2). -/
theorem prime_grid {ι : Type*} [Fintype ι] (v : ι → ℤ) (p : ℕ)
    (hp : p.Prime) (hcard : p=2*Fintype.card ι+3)
    (hn : ∀ i, ¬ (p:ℤ) ∣ v i) :
    ∃ A : ℕ, A < p ∧ ∀ i (z : ℤ), 2 ≤ |(A:ℤ)*v i-p*z| := by
  classical
  let k := Fintype.card ι
  have hpz : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have hpform : (p:ℤ)=2*(k:ℤ)+3 := by exact_mod_cast hcard
  let r (i : ι) := v i % (p:ℤ)
  let c (i : ι) := min (r i) ((p:ℤ)-r i)
  have hr (i : ι) : 0 < r i ∧ r i < p := by
    have hl := Int.emod_nonneg (v i) hpz.ne'
    have hh := Int.emod_lt_of_pos (v i) hpz
    have hz : v i%(p:ℤ) ≠ 0 := fun h => hn i (Int.dvd_of_emod_eq_zero h)
    exact ⟨by dsimp [r]; omega,hh⟩
  have hbounds (i : ι) : 1 ≤ c i ∧ c i ≤ (k:ℤ)+1 := by
    have := hr i
    dsimp only [c]
    omega
  let f (i : ι) : Fin (k+1) := ⟨(c i-1).toNat,by have := hbounds i; omega⟩
  have hmiss : ¬Function.Surjective f := by
    intro h
    have hle := Fintype.card_le_of_surjective f h
    simp only [Fintype.card_fin] at hle
    change k+1 ≤ k at hle
    omega
  unfold Function.Surjective at hmiss
  push Not at hmiss
  obtain ⟨u,hu⟩ := hmiss
  let d := u.val+1
  have hd : 1≤d ∧ (d:ℤ)≤(k:ℤ)+1 := by have := u.isLt; dsimp [d]; omega
  have hneq (i : ι) : c i ≠ d := by
    intro hi
    apply hu i
    apply Fin.ext
    change (c i-1).toNat = u.val
    dsimp [d] at hi
    omega
  have hdp : d<p := by omega
  have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by omega : 0<d) h; omega)).symm
  obtain ⟨A,hAp,hA⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  let B : ℤ := ((d*A/p : ℕ):ℤ)
  have hmul : (d:ℤ)*(A:ℤ) = (p:ℤ)*B+1 := by
    dsimp only [B]
    exact_mod_cast (show d*A=p*((d*A)/p)+1 by have := Nat.mod_add_div (d*A) p; omega)
  refine ⟨A,hAp,?_⟩
  intro i z
  let E := (A:ℤ)*v i-p*z
  change 2≤|E|
  by_contra! hsmall
  have hdiv : (p:ℤ) ∣ v i-d*E := by
    refine ⟨(d:ℤ)*z-B*(v i),?_⟩
    dsimp [E]
    linear_combination -(v i)*hmul
  by_cases hE : E=0
  · simp [hE] at hdiv
    exact hn i hdiv
  have he : E=1 ∨ E= -1 := by have := abs_lt.mp hsmall; omega
  apply hneq i
  have hmin (r' : ℤ) (hh : r i = r') : c i = min r' ((p:ℤ)-r') := by simp only [c,hh]
  rcases he with he | he
  · rw [he,mul_one] at hdiv
    have hmod : (d:ℤ) ≡ v i [ZMOD (p:ℤ)] := Int.modEq_iff_dvd.mpr hdiv
    have hri : r i=d := by
      change (v i)%(p:ℤ)=(d:ℤ)
      exact Eq.trans hmod.symm (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hdp))
    rw [hmin _ hri]; omega
  · rw [he,mul_neg_one,sub_neg_eq_add] at hdiv
    have hmod : ((p:ℤ)-d) ≡ v i [ZMOD (p:ℤ)] := Int.modEq_iff_dvd.mpr (by
      obtain ⟨l,hl⟩ := hdiv
      refine ⟨l-1,?_⟩; linear_combination hl)
    have hri : r i=(p:ℤ)-d := by
      change (v i)%(p:ℤ)=_
      exact Eq.trans hmod.symm (Int.emod_eq_of_lt (by omega) (by omega))
    rw [hmin _ hri]; omega

/-- A positive interval of length 1/(p*(k+2)*M), with an actual
nonnegative start on the denominator-p grid. -/
theorem prime_window {ι : Type*} [Fintype ι] (v : ι → ℤ) (p : ℕ)
    (hp : p.Prime) (hcard : p=2*Fintype.card ι+3)
    (hn : ∀ i, ¬ (p:ℤ) ∣ v i) (M : ℤ) (hM : 0<M)
    (hv : ∀ i, 0≤v i ∧ v i≤M) :
    ∃ A : ℕ, A<p ∧
      let t := (A:ℝ)/p
      let N := (Fintype.card ι:ℝ)+2
      let r := 1/((p:ℝ)*N*M)
      0<r ∧ ∀ x ∈ Set.Icc t (t+r), 0≤x ∧ ∀ i (z : ℤ), 1/N≤|x*v i-z| := by
  obtain ⟨A,hAp,ha⟩ := prime_grid v p hp hcard hn
  let t := (A:ℝ)/p
  let N := (Fintype.card ι:ℝ)+2
  let r := 1/((p:ℝ)*N*M)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hN : 0<N := by dsimp [N]; positivity
  have hform : (p:ℝ)=2*N-1 := by dsimp [N]; rw [hcard]; push_cast; ring
  have ht : 0≤t := div_nonneg (Nat.cast_nonneg A) hp'.le
  have hr : 0<r := by dsimp [r]; positivity
  have hgap : r*(M:ℝ)=2/p-1/N := by dsimp [r]; field_simp; linarith only [hform]
  refine ⟨A,hAp,hr,?_⟩
  intro x hx
  change x ∈ Set.Icc t (t+r) at hx
  refine ⟨ht.trans hx.1,?_⟩
  intro i z
  have hi : (0:ℝ)≤v i := by exact_mod_cast (hv i).1
  have hm : (v i:ℝ)≤M := by exact_mod_cast (hv i).2
  have hdiff : |t*v i-z| = (|(A:ℝ)*v i-p*z|)/(p:ℝ) := by
    rw [←abs_of_pos hp', ←abs_div]
    congr 1
    rw [abs_of_pos hp']
    dsimp [t]
    field_simp
  have hcenter : 2/(p:ℝ)≤|t*v i-z| := by
    rw [hdiff]
    apply div_le_div_of_nonneg_right _ hp'.le
    exact_mod_cast ha i z
  have htri : |t*v i-z| ≤ (x-t)*v i+|x*v i-z| := by
    calc
      _ = |-(x-t)*(v i:ℝ)+(x*v i-z)| := by congr 1; ring
      _ ≤ |-(x-t)*(v i:ℝ)| + |x*v i-z| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg hi]
  have hstep := mul_le_mul (show x-t ≤ r by linarith [hx.2]) hm hi hr.le
  linarith only [htri,hstep,hgap,hcenter]

#print axioms prime_grid
#print axioms prime_window

end LonelyRunner.SlowPrimeGrid
