import SatResolutionRestriction

/-! A 3-CNF family for exact residual memoization. The policy may choose
any unassigned selector using the whole search history, provided that it
finishes selectors before branching on the independent conflict. -/

namespace SatNeuralCache

inductive Var (n : Nat)
  | selector (i : Fin n)
  | shared (i : Fin n)
  | left (i : Fin n)
  | right (i : Fin n)
  | conflictA
  | conflictB
  deriving DecidableEq

def varIndex {n : Nat} (v : Var n) : Nat :=
  match v with
  | .selector i => 4 * i.val
  | .shared i => 4 * i.val + 1
  | .left i => 4 * i.val + 2
  | .right i => 4 * i.val + 3
  | .conflictA => 4 * n
  | .conflictB => 4 * n + 1

theorem varIndex_injective {n : Nat} {a b : Var n} (h : varIndex a = varIndex b) : a = b := by
  cases a <;> cases b <;> simp [varIndex] at h ⊢ <;>
    first | rfl | exact Fin.ext (by omega) | omega

abbrev Lit (n : Nat) := Var n × Bool
abbrev Clause (n : Nat) := List (Lit n)
abbrev Formula (n : Nat) := List (Clause n)
abbrev State (n : Nat) := Fin n → Option Bool

def pos {n : Nat} (v : Var n) : Lit n := (v, true)
def neg {n : Nat} (v : Var n) : Lit n := (v, false)

def marker {n : Nat} (i : Fin n) (bit : Bool) : Clause n :=
  [pos (.shared i), pos (if bit then .right i else .left i)]

def block {n : Nat} (i : Fin n) (bit : Option Bool) : Formula n :=
  match bit with
  | none => [pos (.selector i) :: marker i false, neg (.selector i) :: marker i true]
  | some b => [marker i b]

def core (n : Nat) : Formula n :=
  [[pos .conflictA, pos .conflictB], [pos .conflictA, neg .conflictB],
    [neg .conflictA, pos .conflictB], [neg .conflictA, neg .conflictB]]

def residual {n : Nat} (s : State n) : Formula n :=
  (List.finRange n).flatMap (fun i => block i (s i)) ++ core n

def root (n : Nat) : State n := fun _ => none

def assigned {n : Nat} (s : State n) : Var n → Option Bool
  | .selector i => s i
  | _ => none

def restrictClause {n : Nat} (s : State n) (c : Clause n) : Option (Clause n) :=
  if c.any (fun lit => assigned s lit.1 == some lit.2) then none
  else some (c.filter fun lit => (assigned s lit.1).isNone)

theorem residual_is_restriction {n : Nat} (s : State n) :
    (residual (root n)).filterMap (restrictClause s) = residual s := by
  have localStep (i : Fin n) :
      (block i none).filterMap (restrictClause s) = block i (s i) := by
    cases value : s i with
    | none => simp [block, marker, restrictClause, assigned, pos, neg, value]
    | some b => cases b <;> simp [block, marker, restrictClause, assigned, pos, neg, value]
  simp [residual, root, List.filterMap_append, List.filterMap_flatMap, localStep, core,
    restrictClause, assigned, pos, neg]

/-- Every residual clause has width two or three. Unit propagation therefore
    has no work before the policy finishes splitting selectors. -/
theorem residual_width {n : Nat} (s : State n) {c : Clause n} (hc : c ∈ residual s) :
    c.length = 2 ∨ c.length = 3 := by
  rcases List.mem_append.mp hc with localClause | coreClause
  · obtain ⟨i, _, inside⟩ := List.mem_flatMap.mp localClause
    cases bit : s i with
    | none =>
        simp [bit, block] at inside
        rcases inside with rfl | rfl <;> simp [marker]
    | some b =>
        have eq : c = marker i b := by simpa [block, bit] using inside
        simp [eq, marker]
  · simp [core] at coreClause
    rcases coreClause with rfl | rfl | rfl | rfl <;> simp

/-- The input has exactly two clauses per selector and four conflict clauses. -/
theorem root_size (n : Nat) : (residual (root n)).length = 2 * n + 4 := by
  have count (xs : List (Fin n)) :
      (xs.flatMap fun i => block i none).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, ih]
        change 2 + 2 * xs.length = 2 * xs.length + 2
        omega
  unfold residual root
  rw [List.length_append, count, List.length_finRange]
  rfl

def Satisfies {n : Nat} (a : Var n → Bool) (f : Formula n) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

theorem residual_unsat {n : Nat} (s : State n) (a : Var n → Bool) :
    ¬ Satisfies a (residual s) := by
  intro sat
  have clash : [(Var.conflictA, !(a .conflictA)), (.conflictB, !(a .conflictB))] ∈ core n := by
    cases a .conflictA <;> cases a .conflictB <;> simp [core, pos, neg]
  obtain ⟨l, hl, trueLit⟩ := sat _ (List.mem_append.mpr (.inr clash))
  rcases (List.mem_cons.mp hl) with rfl | other
  · cases h : a .conflictA <;> simp [h] at trueLit
  · have eq : l = (.conflictB, !(a .conflictB)) := by simpa using other
    subst l
    cases h : a .conflictB <;> simp [h] at trueLit

private theorem markerEq {n : Nat} {i j : Fin n} {a b : Bool}
    (eq : marker i a = marker j b) : i = j ∧ a = b := by
  cases a <;> cases b <;> simp [marker, pos] at eq ⊢ <;> assumption

theorem markerMem {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    marker i b ∈ residual s ↔ s i = some b := by
  constructor
  · intro h
    rcases List.mem_append.mp h with indexed | isolated
    · obtain ⟨j, _, inBlock⟩ := List.mem_flatMap.mp indexed
      cases state : s j with
      | none =>
          simp [state, block, marker] at inBlock
      | some a =>
          have eq : marker i b = marker j a := by simpa [state, block] using inBlock
          have ⟨rfl, rfl⟩ := markerEq eq
          exact state
    · simp [core, marker, pos, neg] at isolated
  · intro eq
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, by simp [eq, block]⟩))

/-- The precise variable-labelled CNF recovers the entire partial assignment.
    This holds even if the selector order changes from branch to branch. -/
theorem residual_injective {n : Nat} {s t : State n}
    (eq : residual s = residual t) : s = t := by
  funext i
  cases state : s i with
  | some b =>
      have m := (markerMem s i b).mpr state
      rw [eq] at m
      exact ((markerMem t i b).mp m).symm
  | none =>
      cases there : t i with
      | none => rfl
      | some b =>
          have m := (markerMem t i b).mpr there
          rw [← eq] at m
          have impossible := (markerMem s i b).mp m
          simp [state] at impossible

def setBit {n : Nat} (s : State n) (i : Fin n) (b : Bool) : State n :=
  fun j => if j = i then some b else s j

def openSlots {n : Nat} (s : State n) : List (Fin n) :=
  (List.finRange n).filter fun i => (s i).isNone

private theorem mem_openSlots {n : Nat} {s : State n} {i : Fin n} :
    i ∈ openSlots s ↔ s i = none := by
  simp [openSlots, List.mem_finRange]

private theorem fewerSlots {n : Nat} {s : State n} {i : Fin n} (missing : s i = none)
    (b : Bool) : (openSlots (setBit s i b)).length < (openSlots s).length := by
  have unique : (openSlots (setBit s i b)).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange n)
  have withHead : (i :: openSlots (setBit s i b)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, unique⟩
    simp [mem_openSlots, setBit]
  have covered : i :: openSlots (setBit s i b) ⊆ openSlots s := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | remaining
    · exact mem_openSlots.mpr missing
    · apply mem_openSlots.mpr
      have still := mem_openSlots.mp remaining
      by_cases eq : j = i <;> simp [setBit, eq] at still
      exact still
  exact withHead.length_le_of_subset covered

def complete {n : Nat} (bits : Fin n → Bool) : State n := fun i => some (bits i)

/-- A completed exact-cache exploration of the selector phase. A cache hit
    may reuse an expanded key but cannot omit both successors of a new
    live miss. The selected unassigned coordinate can depend on the state. -/
structure ClosedCache (n : Nat) (keys : List (Formula n)) : Prop where
  hasRoot : residual (root n) ∈ keys
  successors : ∀ s : State n, residual s ∈ keys → (∃ i, s i = none) →
    ∃ i, s i = none ∧ residual (setBit s i false) ∈ keys ∧ residual (setBit s i true) ∈ keys

private def agrees {n : Nat} (s : State n) (bits : Fin n → Bool) : Prop :=
  ∀ i b, s i = some b → bits i = b

private theorem setAgrees {n : Nat} {s : State n} {bits : Fin n → Bool}
    (consistent : agrees s bits) (i : Fin n) : agrees (setBit s i (bits i)) bits := by
  intro j b eq
  by_cases same : j = i
  · simpa [setBit, same] using eq
  · exact consistent j b (by simpa [setBit, same] using eq)

theorem reachesUnderPolicy {n : Nat} {seen : State n → Prop}
    (initial : seen (root n))
    (successors : ∀ s, seen s → (∃ i, s i = none) →
      ∃ i, s i = none ∧ seen (setBit s i false) ∧ seen (setBit s i true))
    (bits : Fin n → Bool) : seen (complete bits) := by
  classical
  have reach (fuel : Nat) :
      ∀ s : State n, (openSlots s).length = fuel → seen s →
        agrees s bits → seen (complete bits) := by
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
        intro s count visited consistent
        by_cases unfinished : ∃ i, s i = none
        · obtain ⟨i, missing, no, yes⟩ := successors s visited unfinished
          have picked : seen (setBit s i (bits i)) := by
            cases h : bits i
            · simpa [h] using no
            · simpa [h] using yes
          have less := fewerSlots missing (bits i)
          rw [count] at less
          exact ih _ less _ rfl picked (setAgrees consistent i)
        · have done : s = complete bits := by
            funext i
            cases info : s i with
            | none => exact False.elim (unfinished ⟨i, info⟩)
            | some b => simp [complete, consistent i b info]
          simpa [done] using visited
  exact reach _ _ rfl initial (by intro i b h; simp [root] at h)

theorem reachesComplete {n : Nat} {keys : List (Formula n)} (cache : ClosedCache n keys)
    (bits : Fin n → Bool) : residual (complete bits) ∈ keys :=
  reachesUnderPolicy cache.hasRoot cache.successors bits

/-- Exact memoization cannot reduce the number of distinct labelled states
    below 2^n for any selector-first adaptive policy on this family. -/
theorem exponentialKeys {n : Nat} {keys : List (Formula n)} (cache : ClosedCache n keys) :
    2 ^ n ≤ keys.length := by
  let all := SatResolutionDag.GuardFamily.assignments n
  let output := fun bits : Fin n → Bool => residual (complete bits)
  have unique : (all.map output).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (SatResolutionDag.GuardFamily.assignments_nodup n)).imp
    intro a b unequal eq
    have same := residual_injective eq
    apply unequal
    funext i
    exact Option.some.inj (congrFun same i)
  have covers : all.map output ⊆ keys := by
    intro f hf
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hf
    exact reachesComplete cache bits
  simpa [all, SatResolutionDag.GuardFamily.assignments_length] using unique.length_le_of_subset covers

/-- A deliberately conservative size measure uses unary variable indices,
    one sign bit per literal, and a delimiter per clause. -/
def inputSize {n : Nat} (f : Formula n) : Nat :=
  (f.map fun c => 1 + (c.map fun l => varIndex l.1 + 2).sum).sum

private theorem sumBound {α : Type} (xs : List α) (cost : α → Nat) (limit : Nat)
    (bounded : ∀ x ∈ xs, cost x ≤ limit) : (xs.map cost).sum ≤ xs.length * limit := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have head := bounded x List.mem_cons_self
      have tail := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
      omega

theorem rootInputSize (n : Nat) : inputSize (residual (root n)) ≤ 48 * ((n + 1) * (n + 1)) := by
  have literalBound (l : Lit n) : varIndex l.1 + 2 ≤ 4 * n + 3 := by
    rcases l with ⟨v, sign⟩
    cases v <;> simp [varIndex] <;> omega
  have clauseBound (c : Clause n) (hc : c ∈ residual (root n)) :
      1 + (c.map fun l => varIndex l.1 + 2).sum ≤ 12 * (n + 1) := by
    have size := sumBound c (fun l => varIndex l.1 + 2) (4 * n + 3) (fun l _ => literalBound l)
    have width : c.length ≤ 3 := (residual_width (root n) hc).elim (by omega) (by omega)
    have bound := Nat.mul_le_mul_right (4 * n + 3) width
    omega
  calc
    _ ≤ (residual (root n)).length * (12 * (n + 1)) := sumBound _ _ _ clauseBound
    _ ≤ (4 * (n + 1)) * (12 * (n + 1)) :=
      Nat.mul_le_mul_right _ (by rw [root_size]; omega)
    _ = 48 * ((n + 1) * (n + 1)) := by
      rw [Nat.mul_mul_mul_comm]

/-- Exponential key growth defeats every polynomial in the input size,
    even with the larger unary-index size measure. -/
theorem noPolynomialKeyBound (coefficient degree : Nat) :
    ∃ n, ∀ keys : List (Formula n), ClosedCache n keys →
      coefficient * (inputSize (residual (root n)) + 1) ^ degree < keys.length := by
  obtain ⟨n, positive, larger⟩ := SatResolutionRestriction.polynomialVsExponential
    coefficient degree
  refine ⟨n, fun keys cache => ?_⟩
  have fit : inputSize (residual (root n)) + 1 ≤
      SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula (144 * n)) + 1 := by
    have bound := rootInputSize n
    have coeff := Nat.mul_le_mul_right ((n + 1) * (n + 1)) (show 48 ≤ 49 by decide)
    have product := Nat.mul_le_mul
      (show 7 * (n + 1) ≤ 144 * n + 1 by omega)
      (show 7 * (n + 1) ≤ 144 * n + 1 by omega)
    rw [Nat.mul_mul_mul_comm] at product
    change 49 * ((n + 1) * (n + 1)) ≤ (144 * n + 1) * (144 * n + 1) at product
    rw [SatResolutionPigeonhole.inputSize]
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit degree))
    (Nat.lt_of_lt_of_le larger (exponentialKeys cache))

/-- One pending request initially. A hit spawns no requests. A miss records
    one new key and may spawn up to two children. Each request pays for its
    local work and, conservatively, a comparison with every stored key. -/
inductive CacheRun {Key : Type} (pool : List Key) (localCost compareCost : Nat) :
    Nat → Nat → Nat → List Key → Prop
  | start : CacheRun pool localCost compareCost 1 0 0 []
  | hit {pending probes work : Nat} {seen : List Key} {key : Key} :
      CacheRun pool localCost compareCost (pending + 1) probes work seen → key ∈ seen →
      CacheRun pool localCost compareCost pending (probes + 1)
        (work + (localCost + seen.length * compareCost)) seen
  | miss {pending probes work children : Nat} {seen : List Key} {key : Key} :
      CacheRun pool localCost compareCost (pending + 1) probes work seen →
      key ∉ seen → key ∈ pool → children ≤ 2 →
      CacheRun pool localCost compareCost (pending + children) (probes + 1)
        (work + (localCost + seen.length * compareCost)) (key :: seen)

theorem CacheRun.accounting {Key : Type} {pool seen : List Key}
    {localCost compareCost pending probes work : Nat}
    (run : CacheRun pool localCost compareCost pending probes work seen) :
    seen.Nodup ∧ seen ⊆ pool ∧ seen.length ≤ probes ∧
    probes + pending ≤ 1 + 2 * seen.length ∧
    work ≤ probes * (localCost + pool.length * compareCost) := by
  induction run with
  | start => exact ⟨.nil, by simp, by simp, by simp, by simp⟩
  | hit _ _ ih =>
      obtain ⟨unique, contained, counts, budgets, costs⟩ := ih
      have cost := Nat.mul_le_mul_right compareCost (unique.length_le_of_subset contained)
      refine ⟨unique, contained, by omega, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | @miss pending probes work children seen key _ fresh inPool childCap ih =>
      obtain ⟨unique, contained, counts, budgets, costs⟩ := ih
      have cost := Nat.mul_le_mul_right compareCost (unique.length_le_of_subset contained)
      refine ⟨List.nodup_cons.mpr ⟨fresh, unique⟩, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | old
        · exact inPool
        · exact contained old
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega

theorem CacheRun.totalWork {Key : Type} {pool seen : List Key}
    {localCost compareCost pending probes work : Nat}
    (run : CacheRun pool localCost compareCost pending probes work seen) :
    work ≤ (1 + 2 * pool.length) * (localCost + pool.length * compareCost) := by
  obtain ⟨unique, covered, _, calls, costs⟩ := run.accounting
  have count := unique.length_le_of_subset covered
  exact Nat.le_trans costs (Nat.mul_le_mul_right _ (by omega))

private theorem whereEveryProbeCosts {Key : Type} {pool seen : List Key}
    {localCost compareCost pending probes work : Nat}
    (run : CacheRun pool localCost compareCost pending probes work seen) (positive : 1 ≤ localCost) :
    probes ≤ work := by
  induction run with
  | start => simp
  | hit _ _ ih => omega
  | miss _ _ _ _ ih => omega

theorem exponentialCacheWork {n : Nat} {pool seen : List (Formula n)}
    {localCost compareCost probes work : Nat}
    (run : CacheRun pool localCost compareCost 0 probes work seen)
    (positive : 1 ≤ localCost) (closed : ClosedCache n seen) :
    2 ^ n ≤ seen.length ∧ 2 ^ n ≤ probes ∧ 2 ^ n ≤ work := by
  have keys := exponentialKeys closed
  have misses := run.accounting.2.2.1
  exact ⟨keys, Nat.le_trans keys misses,
    Nat.le_trans (Nat.le_trans keys misses) (whereEveryProbeCosts run positive)⟩

/-- At each stage a code with w bits describes the key. This captures a
    bounded-frontier argument when the boundary assignment determines
    the residual, or any other proved finite-width key description. -/
def codePool {Key : Type} {stages w : Nat}
    (key : Fin stages → (Fin w → Bool) → Key) : List Key :=
  (List.finRange stages).flatMap fun stage =>
    (SatResolutionDag.GuardFamily.assignments w).map (key stage)

theorem codePoolSize {Key : Type} {stages w : Nat}
    (key : Fin stages → (Fin w → Bool) → Key) :
    (codePool key).length = stages * 2 ^ w := by
  have count (xs : List (Fin stages)) :
      (xs.flatMap fun stage => (SatResolutionDag.GuardFamily.assignments w).map (key stage)).length =
        xs.length * 2 ^ w := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map,
          SatResolutionDag.GuardFamily.assignments_length, List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [ih, Nat.add_comm]
  simpa only [codePool, List.length_finRange] using count (List.finRange stages)

/-- When both stage count and 2^w are polynomial, this gives a polynomial
    total bound, even with linear cache lookup. All non-cache work per
    request, including ranking and propagation, is charged in localCost. -/
theorem boundedWidthCacheWork {Key : Type} {stages w : Nat}
    (key : Fin stages → (Fin w → Bool) → Key) {seen : List Key}
    {localCost compareCost pending probes work : Nat}
    (run : CacheRun (codePool key) localCost compareCost pending probes work seen) :
    seen.length ≤ stages * 2 ^ w ∧
    work ≤ (1 + 2 * (stages * 2 ^ w)) * (localCost + stages * 2 ^ w * compareCost) := by
  obtain ⟨unique, covered, _, _, _⟩ := run.accounting
  exact ⟨by simpa [codePoolSize] using unique.length_le_of_subset covered,
    by simpa [codePoolSize] using run.totalWork⟩

#print axioms residual_is_restriction
#print axioms exponentialCacheWork
#print axioms noPolynomialKeyBound
#print axioms boundedWidthCacheWork

end SatNeuralCache
