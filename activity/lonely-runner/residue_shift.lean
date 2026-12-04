import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace LonelyRunner.ResidueShift

private theorem gap_from_integers (p q radius : ℤ) (hq : 0 < q)
    (hlo : radius ≤ p) (hhi : radius ≤ q-p) (z : ℤ) :
    radius ≤ |p-q*z| := by
  by_cases h : z ≤ 0
  · exact (hlo.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hq.le h])).trans
      (le_abs_self (p-q*z))
  · exact (hhi.trans (show q-p ≤ -(p-q*z) by
      nlinarith [mul_nonneg hq.le (show 0 ≤ z-1 by omega)])).trans (neg_le_abs _)

/-- At time a/d + 1/(N*V) the fastest speed V has clearance 1/N.
The only slower speeds that can lose clearance at the upper endpoint
are those with a*v congruent to -1 modulo d. The middle hypotheses
give the exact speed bound for these residues. The statement uses
integer numerators for distance to every integral lap. -/
theorem shifted_witness {ι : Type*} (v : ι → ℤ) (N d V a : ℤ)
    (hd : 2 ≤ d) (hdN : d ≤ N) (hV : 0 < V) (ha : 0 ≤ a)
    (hdiv : d ∣ V) (hbounded : ∀ i, 0 < v i ∧ v i < V)
    (hnz : ∀ i, (a*v i)%d ≠ 0)
    (hupper : ∀ i, (a*v i)%d = d-1 → d*v i ≤ (N-d)*V) :
    let q := N*d*V
    let j := a*N*V+d
    0 < q ∧ 0 ≤ j ∧ ∀ w : ℤ, (w = V ∨ ∃ i, w = v i) →
      ∀ z : ℤ, d*V ≤ |j*w-q*z| := by
  dsimp only
  have hN : 0 < N := by omega
  have hd' : 0 < d := by omega
  have hq : 0 < N*d*V := mul_pos (mul_pos hN hd') hV
  have hDV := mul_pos hd' hV
  refine ⟨hq, add_nonneg (mul_nonneg (mul_nonneg ha hN.le) hV.le) hd'.le, ?_⟩
  intro w hw z
  rcases hw with hwV | ⟨i,rfl⟩
  · rw [hwV]
    obtain ⟨k,hk⟩ := hdiv
    have hgap := gap_from_integers (d*V) (N*d*V) (d*V) hq le_rfl
      (by nlinarith [mul_nonneg (show 0 ≤ N-2 by omega) hDV.le]) (z-a*k)
    have hid : (a*N*V+d)*V-(N*d*V)*z = d*V-(N*d*V)*(z-a*k) := by
      rw [hk]
      ring
    rw [hid]
    exact hgap
  · let r := (a*v i)%d
    let k := (a*v i)/d
    have decomp : r+d*k = a*v i := Int.emod_add_mul_ediv _ _
    have hr : 1 ≤ r := by
      have := Int.emod_nonneg (a*v i) hd'.ne'
      have := hnz i
      dsimp [r]
      omega
    have hlt : r < d := Int.emod_lt_of_pos _ hd'
    obtain ⟨hv,hvV⟩ := hbounded i
    have hNV := mul_pos hN hV
    have hlo : d*V ≤ N*V*r+d*v i := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdN) hV.le,
        mul_nonneg hNV.le (show 0 ≤ r-1 by omega), mul_nonneg hd'.le hv.le]
    have hhi : d*V ≤ N*d*V-(N*V*r+d*v i) := by
      by_cases he : r = d-1
      · have := hupper i he
        rw [he]
        nlinarith
      · nlinarith [mul_nonneg hNV.le (show 0 ≤ d-2-r by omega),
          mul_nonneg hd'.le (sub_nonneg.mpr hvV.le),
          mul_nonneg (sub_nonneg.mpr hdN) hV.le]
    have hgap := gap_from_integers _ _ _ hq hlo hhi (z-k)
    have hid : (a*N*V+d)*v i-(N*d*V)*z =
        (N*V*r+d*v i)-(N*d*V)*(z-k) := by
      linear_combination -(N*V)*decomp
    rw [hid]
    exact hgap

#print axioms shifted_witness

end LonelyRunner.ResidueShift
