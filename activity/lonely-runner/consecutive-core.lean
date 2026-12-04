import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Basic

/-! For q>0, the clearance condition for w at time a/q is
q ≤ (m+1)*|a*w-q*z| for every integer z. -/

namespace LonelyRunner.ConsecutiveCore

private theorem clears_from_bounds {m q b : ℤ}
    (hm : 0 ≤ m+1) (hq : 0 ≤ q)
    (hlo : q ≤ (m+1)*b) (hhi : q ≤ (m+1)*(q-b)) (z : ℤ) :
    q ≤ (m+1)*|b-q*z| := by
  by_cases hz : z ≤ 0
  · calc
      q ≤ (m+1)*b := hlo
      _ ≤ (m+1)*(b-q*z) := by
        apply mul_le_mul_of_nonneg_left _ hm
        linarith [mul_nonpos_of_nonneg_of_nonpos hq hz]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hm
  · calc
      q ≤ (m+1)*(q-b) := hhi
      _ ≤ (m+1)*(-(b-q*z)) := by
        apply mul_le_mul_of_nonneg_left _ hm
        nlinarith [mul_nonneg hq (show 0 ≤ z-1 by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_abs _) hm

private theorem from_interval {m V u a : ℤ} (hm : 2 ≤ m)
    (hu : 1 ≤ u ∧ u < m) (ha : 0 ≤ a) (hq : 0 < V+u)
    (hlo : V+u ≤ (m+1)*a)
    (hhi : (m-1)*((m+1)*a) ≤ m*(V+u)) :
    ∀ w : ℤ, (1 ≤ w ∧ w < m) ∨ w = V → ∀ z : ℤ,
      V+u ≤ (m+1)*|a*w-(V+u)*z| := by
  have core (w : ℤ) (hw : 1 ≤ w ∧ w < m) (z : ℤ) :
      V+u ≤ (m+1)*|a*w-(V+u)*z| := by
    apply clears_from_bounds (by omega) hq.le
    · calc
        V+u ≤ (m+1)*a := hlo
        _ ≤ (m+1)*(a*w) := by
          apply mul_le_mul_of_nonneg_left _ (by omega)
          nlinarith [mul_nonneg ha (show 0 ≤ w-1 by omega)]
    · have h := mul_le_mul_of_nonneg_right (show w ≤ m-1 by omega)
          (show 0 ≤ (m+1)*a by positivity)
      linarith only [hhi, h]
  intro w hw z
  rcases hw with hw | hw
  · exact core w hw z
  · subst w
    rw [show a*V-(V+u)*z = -(a*u-(V+u)*(a-z)) by ring, abs_neg]
    exact core u hu (a-z)

/-- Every pair grid with sufficiently large denominator succeeds. -/
theorem large_pair (m V u : ℤ) (hm : 2 ≤ m) (hu : 1 ≤ u ∧ u < m)
    (hq : m*(m-1) ≤ V+u) :
    ∃ a : ℤ, 0 ≤ a ∧ ∀ w : ℤ, (1 ≤ w ∧ w < m) ∨ w = V → ∀ z : ℤ,
      V+u ≤ (m+1)*|a*w-(V+u)*z| := by
  let q := V+u
  have hm' : 0 < m+1 := by omega
  have hq' : 0 < q := by dsimp [q]; nlinarith
  let a := (q+m)/(m+1)
  have ha : 0 ≤ a := Int.ediv_nonneg (by omega) hm'.le
  have hdiv := Int.emod_add_mul_ediv (q+m) (m+1)
  have hr₁ := Int.emod_nonneg (q+m) hm'.ne'
  have hr₂ := Int.emod_lt_of_pos (q+m) hm'
  change (q+m)%(m+1) + (m+1)*a = q+m at hdiv
  have hlow : q ≤ (m+1)*a := by omega
  have hupp : (m+1)*a ≤ q+m := by omega
  refine ⟨a, ha, from_interval hm hu ha hq' hlow ?_⟩
  have hb := mul_le_mul_of_nonneg_left hupp (show 0 ≤ m-1 by omega)
  change m*(m-1) ≤ q at hq
  change (m-1)*((m+1)*a) ≤ m*q
  linarith

/-- With moving speeds 1,...,m−1,V there is a successful grid V+u
for a distinct speed u from the consecutive core. -/
theorem exists_pair (m V : ℤ) (hm : 2 ≤ m) (hV : m ≤ V) :
    ∃ u a : ℤ, (1 ≤ u ∧ u < m) ∧ 0 ≤ a ∧
      ∀ w : ℤ, (1 ≤ w ∧ w < m) ∨ w = V → ∀ z : ℤ,
        V+u ≤ (m+1)*|a*w-(V+u)*z| := by
  let k := V/m
  have he := Int.emod_add_mul_ediv V m
  change V%m + m*k = V at he
  have hr := Int.emod_nonneg V (show m ≠ 0 by omega)
  have hr' := Int.emod_lt_of_pos V (show 0 < m by omega)
  have hk : 1 ≤ k := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) (show k ≤ 0 by omega)]
  by_cases h : V%m = 0
  · have hprod : V = m*k := by omega
    have hu : (1 : ℤ) ≤ 1 ∧ 1 < m := by omega
    refine ⟨1,k,hu,by omega,from_interval hm hu (by omega) (by omega) ?_ ?_⟩
    · nlinarith [hprod]
    · rw [hprod]
      nlinarith
  · let u := m - V%m
    have hu : 1 ≤ u ∧ u < m := by dsimp [u]; omega
    have hsum : V+u = m*(k+1) := by dsimp [u]; linarith
    have ha : 0 ≤ k+1 := by omega
    refine ⟨u,k+1,hu,ha,from_interval hm hu ha (by omega) ?_ ?_⟩
    · rw [hsum]
      nlinarith
    · rw [hsum]
      nlinarith

#print axioms large_pair
#print axioms exists_pair

/-- Some denominator A+B*u has an integer multiple of 1/(A+B*u)
in the window [1/(m+1), 1/m], even when A/B is below the core. -/
private theorem interval_for_progression (m A B : ℤ) (hm : 2 ≤ m)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ u l : ℤ, (1 ≤ u ∧ u < m) ∧ 0 ≤ l ∧
      m*l ≤ A+B*u ∧ A+B*u ≤ (m+1)*l := by
  let P := A+B*(m-1)
  let l := P/m
  let r := P%m
  have hdiv : r+m*l=P := Int.emod_add_mul_ediv P m
  have hr : 0 ≤ r := Int.emod_nonneg P (by omega)
  have hrm : r < m := Int.emod_lt_of_pos P (by omega)
  have hP : m ≤ P := by
    dsimp [P]
    nlinarith [mul_nonneg (show 0 ≤ B-1 by omega) (show 0 ≤ m-1 by omega)]
  have hl : 1 ≤ l := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) (show l ≤ 0 by omega)]
  let k := r/B
  have hk : 0 ≤ k := Int.ediv_nonneg hr hB.le
  have hrem := Int.emod_nonneg r hB.ne'
  have hrem' := Int.emod_lt_of_pos r hB
  have hstep : r%B+B*k = r := Int.emod_add_mul_ediv r B
  by_cases h : k ≤ m-2
  · refine ⟨m-1-k,l,by omega,by omega,?_,?_⟩
    · dsimp [P] at hdiv
      linarith
    · have hcap : r%B ≤ l := by
        by_cases hBm : B ≤ m
        · by_contra! hf
          have hb := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ B-2-l by omega)
          dsimp [P] at hdiv
          linarith
        · by_contra! hf
          have hbk := mul_nonneg hB.le hk
          have hb := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-2-l by omega)
          have hbig := mul_nonneg (show 0 ≤ B-m by omega) (show 0 ≤ m-1 by omega)
          dsimp [P] at hdiv
          linarith
      dsimp [P] at hdiv
      linarith
  · refine ⟨1,l,by omega,by omega,?_,?_⟩
    · have hb := mul_nonneg hB.le (show 0 ≤ k-(m-2) by omega)
      dsimp [P] at hdiv
      linarith
    · have hb := mul_nonneg (show 0 ≤ B-1 by omega) (show 0 ≤ m-2 by omega)
      dsimp [P] at hdiv
      linarith

/-- A core B,2B,...,(m-1)B and one coprime positive speed A has a
successful pair containing A. Consequently the placement of A among the
core speeds is unrestricted. -/
theorem scaled_core (m A B : ℤ) (hm : 2 ≤ m) (hA : 0 < A) (hB : 0 < B)
    (hc : IsCoprime A B) :
    ∃ u a : ℤ, (1 ≤ u ∧ u < m) ∧ 0 ≤ a ∧ ∀ v : ℤ,
      ((∃ w : ℤ, (1 ≤ w ∧ w < m) ∧ v = B*w) ∨ v=A) → ∀ z : ℤ,
      A+B*u ≤ (m+1)*|a*v-(A+B*u)*z| := by
  obtain ⟨u,l,hu,hl,hlow,hhigh⟩ := interval_for_progression m A B hm hA hB
  obtain ⟨x,y,hbez⟩ := hc
  let q := A+B*u
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [mul_nonneg hB.le (show 0 ≤ u by omega)]
  let c := l*(y-x*u)
  have hcB : c*B = l-q*(l*x) := by
    dsimp [c,q]
    linear_combination l*hbez
  let a := c%q
  have ha : 0 ≤ a := Int.emod_nonneg c hq.ne'
  have hmod : a+q*(c/q)=c := Int.emod_add_mul_ediv c q
  let e := l*x + (c/q)*B
  have he : a*B = l-q*e := by
    dsimp [e]
    linear_combination hcB + B*hmod
  have hcore (w : ℤ) (hw : 1 ≤ w ∧ w < m) (z : ℤ) :
      q ≤ (m+1)*|a*(B*w)-q*z| := by
    rw [show a*(B*w)-q*z = l*w-q*(z+e*w) by linear_combination w*he]
    apply clears_from_bounds (by omega) hq.le
    · change q ≤ (m+1)*l at hhigh
      have hb := mul_nonneg hl (show 0 ≤ w-1 by omega)
      have h := mul_le_mul_of_nonneg_left (show l ≤ l*w by nlinarith)
          (show 0 ≤ m+1 by omega)
      linarith
    · change m*l ≤ q at hlow
      change q ≤ (m+1)*l at hhigh
      have hb := mul_nonneg hl (show 0 ≤ m-1-w by omega)
      have h := mul_le_mul_of_nonneg_left (show l ≤ q-l*w by nlinarith)
          (show 0 ≤ m+1 by omega)
      linarith
  refine ⟨u,a,hu,ha,?_⟩
  intro v hv z
  rcases hv with ⟨w,hw,rfl⟩ | rfl
  · exact hcore w hw z
  · change q ≤ (m+1)*|a*v-q*z|
    rw [show a*v-q*z = -(a*(B*u)-q*(a-z)) by dsimp [q]; ring, abs_neg]
    exact hcore u hu (a-z)

#print axioms scaled_core

/-- If the exceptional relative speed is irrational, every pair with that
speed gives a grid time of strict clearance. -/
theorem irrational_core (m u : ℤ) (hm : 2 ≤ m) (hu : 1 ≤ u ∧ u < m)
    (V : ℝ) (hV : 0 < V) (hirr : ∀ n k : ℤ, n ≠ 0 → (n:ℝ)*V ≠ k) :
    ∃ a : ℤ, 0 ≤ a ∧ ∀ v : ℝ,
      ((∃ w : ℤ, (1 ≤ w ∧ w < m) ∧ v=w) ∨ v=V) → ∀ z : ℤ,
      1 / ((m : ℝ)+1) < |((a : ℝ)/(V+u))*v-z| := by
  let q : ℝ := V+u
  have hq : 0 < q := by
    dsimp [q]
    have : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    linarith
  have hd : Dense (AddSubgroup.closure ({q⁻¹,1} : Set ℝ) : Set ℝ) := by
    rcases (AddSubgroup.closure ({q⁻¹,1} : Set ℝ)).dense_or_cyclic with hd | ⟨g,hg⟩
    · exact hd
    · have hsub : ({q⁻¹,1} : Set ℝ) ⊆ Set.range (fun n : ℤ => n • g) := by
        rw [← AddSubgroup.coe_zmultiples, AddSubgroup.zmultiples_eq_closure, ← hg]
        exact AddSubgroup.subset_closure
      obtain ⟨⟨n,hn⟩,⟨k,hk⟩⟩ := Set.pair_subset_iff.mp hsub
      simp only [zsmul_eq_mul] at hn hk
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp_all
      exfalso
      apply hirr n (k-n*u) hn0
      push_cast
      have h1 : (n:ℝ)*g*q = 1 := by rw [hn, inv_mul_cancel₀ hq.ne']
      have h2 : (k:ℝ) = (n:ℝ)*q := by
        linear_combination (n*q)*hk - k*h1
      dsimp [q] at h2
      linarith
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hI : (1 : ℝ)/((m : ℝ)+1) < 1/m := by gcongr; linarith
  obtain ⟨t, ht, hlo, hhi⟩ := hd.exists_between hI
  obtain ⟨c,b,hb⟩ := AddSubgroup.mem_closure_pair.mp ht
  have hrep : (c : ℝ)/q = t-b := by
    simp only [zsmul_eq_mul, mul_one] at hb
    simpa [div_eq_mul_inv] using (eq_sub_of_add_eq hb)
  have hcore (w : ℤ) (hw : 1 ≤ w ∧ w < m) (z : ℤ) :
      1/((m:ℝ)+1) < |((c:ℝ)/q)*w-z| := by
    have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw.1
    have hwm : (w:ℝ) ≤ (m:ℝ)-1 := by exact_mod_cast (show w ≤ m-1 by omega)
    have htpos : 0 ≤ t := le_trans (by positivity) hlo.le
    have htw : t ≤ t*(w:ℝ) := by nlinarith [mul_nonneg htpos (sub_nonneg.mpr hw')]
    have htu : t * (w:ℝ) ≤ t*((m:ℝ)-1) := mul_le_mul_of_nonneg_left hwm htpos
    have hbound : t*(m:ℝ) < 1 := (lt_div_iff₀ hmp).mp hhi
    rw [hrep, show (t-(b:ℝ))*w-z = t*w-((b*w+z:ℤ):ℝ) by push_cast; ring]
    by_cases hn : b*w+z ≤ 0
    · have hn' : ((b*w+z:ℤ):ℝ) ≤ 0 := by exact_mod_cast hn
      linarith [le_abs_self (t*w-((b*w+z:ℤ):ℝ))]
    · have hn' : (1:ℝ) ≤ ((b*w+z:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ b*w+z by omega)
      linarith [neg_le_abs (t*w-((b*w+z:ℤ):ℝ))]
  have hall (v : ℝ) (hv : (∃ w : ℤ, (1 ≤ w ∧ w < m) ∧ v=w) ∨ v=V) (z : ℤ) :
      1/((m:ℝ)+1) < |((c:ℝ)/q)*v-z| := by
    rcases hv with ⟨w,hw,rfl⟩ | h
    · exact hcore w hw z
    · subst v
      rw [show ((c:ℝ)/q)*V-z = -(((c:ℝ)/q)*u-((c-z:ℤ):ℝ)) by
        have hs : ((c:ℝ)/q)*(V+u) = c := div_mul_cancel₀ _ hq.ne'
        push_cast
        linarith [mul_add ((c:ℝ)/q) V (u:ℝ)], abs_neg]
      exact hcore u hu (c-z)
  by_cases hc : 0 ≤ c
  · exact ⟨c,hc,hall⟩
  · refine ⟨-c,by omega,?_⟩
    intro v hv z
    change 1/((m:ℝ)+1) < |((-c:ℤ):ℝ)/q*v-z|
    rw [show ((-c:ℤ):ℝ)/q*v-z = -((c:ℝ)/q*v-((-z:ℤ):ℝ)) by push_cast; ring, abs_neg]
    exact hall v hv (-z)

#print axioms irrational_core

end LonelyRunner.ConsecutiveCore
