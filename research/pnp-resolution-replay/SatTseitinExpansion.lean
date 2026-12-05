import SatTseitinGirth

namespace SatTseitinExpansion

/-- Abstraction of the partition after deletions. Each row records a
component's vertex count and its boundary size in the original graph. -/
abbrev Part := Nat × Nat

def vertices (parts : List Part) : Nat := (parts.map Prod.fst).sum
def boundaries (parts : List Part) : Nat := (parts.map Prod.snd).sum

private theorem expansionSum (numerator denominator : Nat) (parts : List Part)
    (each : ∀ p ∈ parts, numerator * p.1 ≤ denominator * p.2) :
    numerator * vertices parts ≤ denominator * boundaries parts := by
  induction parts with
  | nil => simp [vertices, boundaries]
  | cons p ps ih =>
    have head := each p (by simp)
    have tail := ih (fun q hq => each q (by simp [hq]))
    simp only [vertices, boundaries, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

/-- Each original boundary edge is charged at its two ends. The
expansion constant is numerator / denominator with positive denominator,
so this also applies when expansion is less than one. -/
theorem giantExists (numerator denominator n k : Nat) (parts : List Part)
    (tot : vertices parts = n) (charge : boundaries parts ≤ 2 * k)
    (expand : ∀ p ∈ parts, 2 * p.1 ≤ n → numerator * p.1 ≤ denominator * p.2)
    (smallBudget : denominator * (2 * k) < numerator * n) :
    ∃ p ∈ parts, n < 2 * p.1 := by
  by_cases existsGiant : ∃ p ∈ parts, n < 2 * p.1
  · exact existsGiant
  · have sum := expansionSum numerator denominator parts fun p mem =>
      expand p mem (Nat.le_of_not_gt fun large => existsGiant ⟨p, mem, large⟩)
    rw [tot] at sum
    exact False.elim (Nat.not_le_of_lt smallBudget
      (Nat.le_trans sum (Nat.mul_le_mul_left denominator charge)))

/-- Expansion also bounds the number of vertices outside a giant. -/
theorem outsideBudget {numerator denominator n k giant boundary : Nat} (large : n < 2 * giant)
    (expand : 2 * (n - giant) ≤ n → numerator * (n - giant) ≤ denominator * boundary)
    (cutDeleted : boundary ≤ k) :
    numerator * (n - giant) ≤ denominator * k :=
  Nat.le_trans (expand (by omega)) (Nat.mul_le_mul_left denominator cutDeleted)

/-- Retaining a chosen side of a bridge can preserve odd charge. The
charge bit of each child is its charge before deletion XOR the edge
value, since exactly one endpoint is on each side. -/
theorem keepOddAcrossBridge (a b : Bool) (odd : xor a b = true) :
    ∃ value : Bool, xor a value = true ∧ xor b value = false ∧
      ∀ x : Bool, xor a x = true → x = value := by
  cases a <;> cases b <;> simp_all

/-- A nonbridge's endpoints remain in one component, so the two flips
cancel in its total charge, for either assigned value. -/
theorem keepOddAcrossNonbridge (value : Bool) :
    xor (xor true value) value = true := by
  cases value <;> rfl

private theorem cutSum (parts : List Part)
    (each : ∀ p ∈ parts, 3 ≤ p.2) : 3 * parts.length ≤ boundaries parts := by
  induction parts with
  | nil => simp [boundaries]
  | cons p ps ih =>
    have head := each p (by simp)
    have tail := ih (fun q hq => each q (by simp [hq]))
    simp only [boundaries, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.mul_one] at *
    omega

/-- For an initially connected graph, every bridge deletion increases
the number of parts by one. After at least one split, a 3-edge-connected
input charges each current part at least three original cut edges. -/
theorem nonbridgeDeletionBudget (parts : List Part) {bridges free k : Nat}
    (deleted : bridges + free = k) (partsCount : parts.length = bridges + 1)
    (charge : boundaries parts ≤ 2 * k)
    (cut : bridges > 0 → ∀ p ∈ parts, 3 ≤ p.2) :
    k ≤ 3 * free := by
  by_cases split : bridges > 0
  · have sum := cutSum parts (cut split)
    omega
  · omega

/-- Prefixes of the odd-component search keep either one child
(a bridge or forced edge) or both children (a nonbridge decision). -/
inductive HistoryPrefix : Nat → Type where
  | leaf : HistoryPrefix 0
  | keepOne {k : Nat} : HistoryPrefix k → HistoryPrefix (k+1)
  | keepBoth {k : Nat} : HistoryPrefix k → HistoryPrefix k → HistoryPrefix (k+1)

def HistoryPrefix.leaves {k : Nat} : HistoryPrefix k → Nat
  | .leaf => 1
  | .keepOne tail => tail.leaves
  | .keepBoth left right => left.leaves + right.leaves

def HistoryPrefix.minForks {k : Nat} : HistoryPrefix k → Nat
  | .leaf => 0
  | .keepOne tail => tail.minForks
  | .keepBoth left right => min left.minForks right.minForks + 1

theorem HistoryPrefix.leavesLower {k : Nat} (run : HistoryPrefix k) :
    2 ^ run.minForks ≤ run.leaves := by
  induction run with
  | leaf => decide
  | keepOne tail ih => exact ih
  | keepBoth left right hl hr =>
    have lowerLeft := Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_left left.minForks right.minForks)) hl
    have lowerRight := Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_right left.minForks right.minForks)) hr
    simp only [HistoryPrefix.leaves, HistoryPrefix.minForks, Nat.pow_succ]
    omega

/-- The outcome is a count of histories, before identifying cache keys. -/
theorem historiesBeforeCaching {k : Nat} (run : HistoryPrefix k)
    (budget : k ≤ 3 * run.minForks) :
    2 ^ (k / 3) ≤ run.leaves := by
  exact Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k / 3 ≤ run.minForks))
    run.leavesLower

def HistoryPrefix.forkCounts {k : Nat} : HistoryPrefix k → List Nat
  | .leaf => [0]
  | .keepOne tail => tail.forkCounts
  | .keepBoth left right => (left.forkCounts ++ right.forkCounts).map Nat.succ

theorem HistoryPrefix.minForks_mem {k : Nat} (run : HistoryPrefix k) :
    run.minForks ∈ run.forkCounts := by
  induction run with
  | leaf => simp [HistoryPrefix.minForks, HistoryPrefix.forkCounts]
  | keepOne tail ih => exact ih
  | keepBoth left right hl hr =>
    simp only [HistoryPrefix.minForks, HistoryPrefix.forkCounts]
    apply List.mem_map.mpr
    refine ⟨min left.minForks right.minForks, ?_, rfl⟩
    by_cases ordered : left.minForks ≤ right.minForks
    · rw [Nat.min_eq_left ordered]
      exact List.mem_append_left _ hl
    · rw [Nat.min_eq_right (by omega)]
      exact List.mem_append_right _ hr

/-- Each history is accounted for by the final partition of the original
graph. All components, including even components left unopened, enter
this accounting. Distinct histories can still share canonical keys. -/
theorem exponentialHistoriesFromPartitions {k : Nat} (run : HistoryPrefix k)
    (account : ∀ free ∈ run.forkCounts, ∃ (bridges : Nat) (parts : List Part),
      bridges + free = k ∧ parts.length = bridges + 1 ∧
      boundaries parts ≤ 2 * k ∧ (bridges > 0 → ∀ p ∈ parts, 3 ≤ p.2)) :
    2 ^ (k / 3) ≤ run.leaves := by
  obtain ⟨_, parts, count, num, charge, cut⟩ := account run.minForks run.minForks_mem
  exact historiesBeforeCaching run (nonbridgeDeletionBudget parts count num charge cut)

private theorem sumBound (sizes : List Nat) (cap : Nat)
    (bounded : ∀ size ∈ sizes, size ≤ cap) : sizes.sum ≤ sizes.length * cap := by
  induction sizes with
  | nil => simp
  | cons size rest ih =>
    have head := bounded size (by simp)
    have tail := ih (fun t ht => bounded t (by simp [ht]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- With one bucket for each canonical key, the remaining proof
obligation is a uniform upper bound on the size of its history bucket. -/
theorem collisionBudget {k cap : Nat} (run : HistoryPrefix k)
    (budget : k ≤ 3 * run.minForks) (keyBucketSizes : List Nat)
    (cover : run.leaves ≤ keyBucketSizes.sum)
    (bounded : ∀ size ∈ keyBucketSizes, size ≤ cap) :
    2 ^ (k / 3) ≤ keyBucketSizes.length * cap :=
  Nat.le_trans (historiesBeforeCaching run budget)
    (Nat.le_trans cover (sumBound keyBucketSizes cap bounded))

theorem exponentAfterMerging {k loss : Nat} (run : HistoryPrefix k)
    (budget : k ≤ 3 * run.minForks) (lossBound : loss ≤ k / 3)
    (keyBucketSizes : List Nat) (cover : run.leaves ≤ keyBucketSizes.sum)
    (bounded : ∀ size ∈ keyBucketSizes, size ≤ 2 ^ loss) :
    2 ^ (k / 3 - loss) ≤ keyBucketSizes.length := by
  have total := collisionBudget run budget keyBucketSizes cover bounded
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ loss) _ (Nat.pow_pos (by decide : 0 < 2))
  rw [← Nat.pow_add, Nat.sub_add_cancel lossBound]
  exact total

#print axioms giantExists
#print axioms keepOddAcrossBridge
#print axioms nonbridgeDeletionBudget
#print axioms exponentialHistoriesFromPartitions
#print axioms exponentAfterMerging

end SatTseitinExpansion
