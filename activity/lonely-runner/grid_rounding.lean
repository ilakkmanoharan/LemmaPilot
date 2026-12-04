import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
At time t, a relative speed w clears radius δ on the unit circle exactly
when δ ≤ |t*w-z| for every integer z. Rounding one time for a set of
speeds to the pair-sum grid of an additional speed preserves clearance
if the loss M/(2q) is covered by the original margin.
-/

namespace LonelyRunner.GridRounding

/-- For any member s of S, rounding to the grid with denominator V+s
copies s's clearance to V and costs at most M/(2*(V+s)) on S. -/
theorem extend_at_pair_sum (S : Set ℝ) (V s M t d δ : ℝ)
    (hs : s ∈ S) (hq : 0 < V + s) (ht : 0 ≤ t)
    (hbound : ∀ w ∈ S, |w| ≤ M)
    (hclear : ∀ w ∈ S, ∀ z : ℤ, d ≤ |t * w - z|)
    (hmargin : M / (2 * (V + s)) ≤ d - δ) :
    ∃ a : ℤ, 0 ≤ a ∧
      ∀ w ∈ insert V S, ∀ z : ℤ, δ ≤ |((a : ℝ) / (V + s)) * w - z| := by
  let q := V + s
  let a := round (q * t)
  have hq' : 0 < q := hq
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by positivity)
  have hstep : |t - (a : ℝ) / q| ≤ (1 / 2) / q := by
    rw [← mul_div_cancel_right₀ t hq'.ne', ← sub_div, abs_div, abs_of_pos hq']
    exact div_le_div_of_nonneg_right (by simpa [a, mul_comm] using abs_sub_round (q * t)) hq'.le
  have hretained (w : ℝ) (hw : w ∈ S) (z : ℤ) :
      δ ≤ |((a : ℝ) / q) * w - z| := by
    have hshift := mul_le_mul hstep (hbound w hw) (abs_nonneg w)
      (show 0 ≤ (1 / 2 : ℝ) / q by positivity)
    have htriangle : |t * w - z| ≤ |(t - (a : ℝ) / q) * w| +
        |((a : ℝ) / q) * w - z| := by
      calc
        _ = |(t - (a : ℝ) / q) * w + (((a : ℝ) / q) * w - z)| := by
          congr 1
          ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul] at htriangle
    have hcost : ((1 / 2 : ℝ) / q) * M = M / (2 * (V + s)) := by
      dsimp [q]
      field_simp
    rw [hcost] at hshift
    linarith [hclear w hw z]
  refine ⟨a, ha, ?_⟩
  intro w hw z
  rcases Set.mem_insert_iff.mp hw with hwV | hw
  · subst w
    have hsum : ((a : ℝ) / q) * (V + s) = a := div_mul_cancel₀ _ hq'.ne'
    have hcopy : ((a : ℝ) / q) * V - z =
        -(((a : ℝ) / q) * s - ((a - z : ℤ) : ℝ)) := by
      push_cast
      linarith [mul_add ((a : ℝ) / q) V s]
    change δ ≤ |((a : ℝ) / q) * V - z|
    rw [hcopy, abs_neg]
    exact hretained s hs (a - z)
  · exact hretained w hw z

#print axioms extend_at_pair_sum

end LonelyRunner.GridRounding
