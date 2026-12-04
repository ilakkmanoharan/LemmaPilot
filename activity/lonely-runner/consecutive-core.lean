import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

end LonelyRunner.ConsecutiveCore
