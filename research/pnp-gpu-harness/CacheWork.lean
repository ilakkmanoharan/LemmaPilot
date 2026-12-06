import SatNeuralCache

namespace GpuHarness
open SatNeuralCache

/-- Add a separate scheduling ledger to the budgeted cache trace.
Each entered request pays at most `scheduleCost` for dispatch, retirement,
and its share of child submissions and the join. -/
theorem scheduledTotalWork {Key : Type} {pool seen : List Key}
    {localCost compareCost scheduleCost scheduling pending probes work : Nat}
    (run : CacheRun pool localCost compareCost pending probes work seen)
    (dispatch : scheduling ≤ probes * scheduleCost) :
    work + scheduling ≤ (1 + 2 * pool.length) *
      (localCost + pool.length * compareCost + scheduleCost) := by
  obtain ⟨distinct, covered, _, requests, costs⟩ := run.accounting
  have size := distinct.length_le_of_subset covered
  have probeCap : probes ≤ 1 + 2 * pool.length := by omega
  have a := Nat.mul_le_mul_right (localCost + pool.length * compareCost) probeCap
  have b := Nat.mul_le_mul_right scheduleCost probeCap
  rw [Nat.mul_add]
  omega

/-- A polynomial pool and quadratic cost ceilings give an explicit
polynomial serial work bound even for linear scan lookup. -/
theorem quadraticPoolPolynomial {Key : Type} {pool seen : List Key}
    {localCost compareCost scheduleCost scheduling pending probes work n c : Nat}
    (run : CacheRun pool localCost compareCost pending probes work seen)
    (dispatch : scheduling ≤ probes * scheduleCost)
    (keys : pool.length ≤ (n + 1) ^ 2)
    (step : localCost + scheduleCost ≤ c * (n + 1) ^ 2)
    (compare : compareCost ≤ c * (n + 1) ^ 2) :
    work + scheduling ≤ 6 * c * (n + 1) ^ 6 := by
  let b := (n + 1) ^ 2
  change pool.length ≤ b at keys
  change localCost + scheduleCost ≤ c * b at step
  change compareCost ≤ c * b at compare
  have bpos : 1 ≤ b := Nat.pow_pos (Nat.succ_pos n)
  have costProd := Nat.mul_le_mul keys compare
  have costSum : localCost + pool.length * compareCost + scheduleCost ≤
      c * b + b * (c * b) := by omega
  have cb : c * b ≤ b * (c * b) :=
    Nat.le_mul_of_pos_left _ bpos
  have stepCap : localCost + pool.length * compareCost + scheduleCost ≤
      2 * (b * (c * b)) := by omega
  have requests : 1 + 2 * pool.length ≤ 3 * b := by omega
  have bound := Nat.le_trans (scheduledTotalWork run dispatch) (Nat.mul_le_mul requests stepCap)
  have eq : 3 * b * (2 * (b * (c * b))) = 6 * c * (n + 1) ^ 6 := by
    calc
      _ = (3 * 2) * c * (b * (b * b)) := by ac_rfl
      _ = _ := by
        have power : b * (b * b) = (n + 1) ^ 6 := by
          simp only [b, show 6 = 2 + (2 + 2) by decide, Nat.pow_add]
        rw [show 3 * 2 = 6 by decide, power]
  exact Nat.le_trans bound (Nat.le_of_eq eq)

end GpuHarness

#print axioms GpuHarness.scheduledTotalWork
#print axioms GpuHarness.quadraticPoolPolynomial
