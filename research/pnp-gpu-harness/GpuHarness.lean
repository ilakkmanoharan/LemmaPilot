import SatBoundary

namespace GpuHarness
open SatBoundary ConflictCaching ResidualSubsumption

def core : CNF :=
  binaryConflict.flatMap fun c => [c ++ [(2, true)], c ++ [(2, false)]]

def padded (extra : Nat) : CNF :=
  core ++ (List.range extra).map (fun i => [(i + 3, true), (0, true), (1, true)])

theorem paddedUnsat (extra : Nat) : ¬ ∃ a, Satisfies a (padded extra) := by
  rintro ⟨a, h⟩
  apply ImplicationCache.padded_binary_conflict_unsat
  exact ⟨a, fun c hc => h c (List.mem_append_left _ hc)⟩

theorem paddedClauseCount (extra : Nat) : (padded extra).length = 8 + extra := by
  simp [padded, core, binaryConflict]; omega

/-- In a batched leaf check, a worker handles at most one candidate per round. -/
theorem leafCapacity {n workers rounds : Nat}
    (capacity : (InputCache.keys n).length ≤ workers * rounds) :
    2 ^ n ≤ workers * rounds := by
  simpa only [InputCache.keys_length] using capacity

/-- A single simultaneous checking round needs a worker for every candidate. -/
theorem oneRoundRequiresExponentialWorkers {n workers : Nat}
    (capacity : (InputCache.keys n).length ≤ workers * 1) :
    2 ^ n ≤ workers := by
  simpa using leafCapacity capacity

theorem suppliedPolicyLeafCount {S : Type} (child : S → Bool → S)
    (n : Nat) (s : S) : AdaptiveOrdering.leaves child n s = 2 ^ n :=
  AdaptiveOrdering.full_expansion_leaves child n s

end GpuHarness

#print axioms GpuHarness.paddedUnsat
#print axioms GpuHarness.paddedClauseCount
#print axioms GpuHarness.leafCapacity
#print axioms GpuHarness.oneRoundRequiresExponentialWorkers
#print axioms GpuHarness.suppliedPolicyLeafCount
