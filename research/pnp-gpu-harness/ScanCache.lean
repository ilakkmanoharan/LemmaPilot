import SatNeuralCache

/-! Connected, labelled residuals from a scan-inspired selector order.
The solver performs unit propagation and connected component splitting,
then branches on the least unassigned selector, visiting both children
on an unsatisfiable input. After selectors it uses any complete search.
The key is the exact labelled residual CNF. -/

namespace ScanCache

open SatNeuralCache

def bridge {n : Nat} (i : Fin n) : Clause n :=
  [pos (.shared i), pos .conflictA]

def anchor (n : Nat) : Clause n :=
  [pos .conflictA, pos .conflictB]

def connectedResidual {n : Nat} (s : State n) : Formula n :=
  residual s ++ (List.finRange n).map bridge

theorem restrictRoot {n : Nat} (s : State n) :
    (connectedResidual (root n)).filterMap (restrictClause s) = connectedResidual s := by
  simp [connectedResidual, List.filterMap_append, residual_is_restriction,
    List.filterMap_map, Function.comp_def, bridge, restrictClause, assigned, pos]

theorem noUnitOrEmpty {n : Nat} (s : State n) {c : Clause n}
    (hc : c ∈ connectedResidual s) : 2 ≤ c.length ∧ c.length ≤ 3 := by
  rcases List.mem_append.mp hc with old | link
  · rcases residual_width s old with h | h <;> omega
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp link
    simp [bridge]

/-- Adjacency in the clause graph uses an unsigned shared variable. -/
def Touches {n : Nat} (a b : Clause n) : Prop :=
  ∃ x y : Lit n, x ∈ a ∧ y ∈ b ∧ x.1 = y.1

theorem reachesAnchor {n : Nat} (s : State n) {c : Clause n}
    (hc : c ∈ connectedResidual s) :
    anchor n ∈ connectedResidual s ∧
    (Touches c (anchor n) ∨
      ∃ d ∈ connectedResidual s, Touches c d ∧ Touches d (anchor n)) := by
  have anchorMem : anchor n ∈ connectedResidual s := by
    simp [connectedResidual, residual, anchor, core]
  have bridgeMem (i : Fin n) : bridge i ∈ connectedResidual s :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  have bridgeTouch (i : Fin n) : Touches (bridge i) (anchor n) :=
    ⟨pos .conflictA, pos .conflictA, by simp [bridge], by simp [anchor], rfl⟩
  refine ⟨anchorMem, ?_⟩
  rcases List.mem_append.mp hc with old | links
  · rcases List.mem_append.mp old with blocks | center
    · obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp blocks
      have shared : pos (.shared i) ∈ c := by
        cases h : s i with
        | none =>
          simp [block, h] at mem
          rcases mem with rfl | rfl <;> simp [marker]
        | some b =>
          have eq : c = marker i b := by simpa [block, h] using mem
          simp [eq, marker]
      exact .inr ⟨bridge i, bridgeMem i, ⟨_, _, shared, by simp [bridge], rfl⟩, bridgeTouch i⟩
    · left
      simp [core] at center
      rcases center with rfl | rfl | rfl | rfl <;>
        exact ⟨_, pos .conflictA, List.mem_cons_self, by simp [anchor], rfl⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp links
    exact .inl (bridgeTouch i)

theorem connectedInjective {n : Nat} {s t : State n}
    (eq : connectedResidual s = connectedResidual t) : s = t :=
  residual_injective (List.append_cancel_right eq)

theorem connectedUnsat {n : Nat} (s : State n) :
    ¬ ∃ a : Var n → Bool, ∀ c ∈ connectedResidual s, ∃ l ∈ c, a l.1 = l.2 := by
  rintro ⟨a, sat⟩
  exact residual_unsat s a (fun c hc => sat c (List.mem_append.mpr (.inl hc)))

/-- At each cached selector-phase key, the least open index is expanded.
Cache hits reuse that expansion. The definition counts recorded keys,
including the depth-n frontier before branching on any other variable. -/
structure ScanTrace (n : Nat) (keys : List (Formula n)) : Prop where
  initial : connectedResidual (root n) ∈ keys
  next : ∀ s i, connectedResidual s ∈ keys → s i = none →
    (∀ j : Fin n, j < i → s j ≠ none) →
    connectedResidual (setBit s i false) ∈ keys ∧
    connectedResidual (setBit s i true) ∈ keys

private theorem leastOpen {n : Nat} (s : State n) (h : ∃ i, s i = none) :
    ∃ i, s i = none ∧ ∀ j : Fin n, j < i → s j ≠ none := by
  obtain ⟨i, hi⟩ := h
  suffices aux : ∀ k, ∀ i : Fin n, i.val = k → s i = none →
      ∃ j, s j = none ∧ ∀ l : Fin n, l < j → s l ≠ none from aux _ i rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i eq openI
    by_cases earlier : ∃ j : Fin n, j < i ∧ s j = none
    · obtain ⟨j, lt, openJ⟩ := earlier
      change j.val < i.val at lt
      exact ih j.val (eq ▸ lt) j rfl openJ
    · exact ⟨i, openI, fun j lt empty => earlier ⟨j, lt, empty⟩⟩

theorem exponentialKeys {n : Nat} {keys : List (Formula n)} (trace : ScanTrace n keys) :
    2 ^ n ≤ keys.length := by
  let all := SatResolutionDag.GuardFamily.assignments n
  let key := fun bits : Fin n → Bool => connectedResidual (complete bits)
  have distinct : (all.map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (SatResolutionDag.GuardFamily.assignments_nodup n)).imp
    intro a b ne eq
    apply ne
    funext i
    exact Option.some.inj (congrFun (connectedInjective eq) i)
  have subset : all.map key ⊆ keys := by
    intro f hf
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hf
    refine reachesUnderPolicy (seen := fun s => connectedResidual s ∈ keys)
      trace.initial ?_ bits
    intro s inTrace missing
    obtain ⟨i, empty, first⟩ := leastOpen s missing
    exact ⟨i, empty, trace.next s i inTrace empty first⟩
  simpa [all, SatResolutionDag.GuardFamily.assignments_length] using
    distinct.length_le_of_subset subset

theorem rootClauseCount (n : Nat) :
    (connectedResidual (root n)).length = 3 * n + 4 := by
  simp [connectedResidual, root_size]
  omega

/-- Even a unary-numbered DIMACS-style representation is quadratic. -/
theorem rootInputSize (n : Nat) :
    inputSize (connectedResidual (root n)) ≤ 64 * ((n + 1) * (n + 1)) := by
  let bridgeCost := fun i : Fin n =>
    1 + ((bridge i).map fun l => varIndex l.1 + 2).sum
  have count (xs : List (Fin n)) :
      (xs.map bridgeCost).sum ≤ xs.length * (16 * (n + 1)) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have cost : bridgeCost i ≤ 16 * (n + 1) := by
        have hi := i.isLt
        simp [bridgeCost, bridge, pos, varIndex]
        omega
      simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add cost ih
  have extra := count (List.finRange n)
  rw [List.length_finRange] at extra
  have cap := Nat.mul_le_mul_right (16 * (n + 1)) (Nat.le_succ n)
  have base := SatNeuralCache.rootInputSize n
  have decomposition : inputSize (connectedResidual (root n)) =
      inputSize (residual (root n)) + ((List.finRange n).map bridgeCost).sum := by
    simp only [inputSize, connectedResidual, List.map_append, List.sum_append, List.map_map]
    rfl
  rw [decomposition]
  calc
    _ ≤ 48 * ((n + 1) * (n + 1)) + (n + 1) * (16 * (n + 1)) :=
      Nat.add_le_add base (Nat.le_trans extra cap)
    _ = _ := by
      rw [show (n + 1) * (16 * (n + 1)) = 16 * ((n + 1) * (n + 1)) by ac_rfl,
        ← Nat.add_mul]

theorem noPolynomialKeyBound (coefficient degree : Nat) :
    ∃ n, ∀ keys : List (Formula n), ScanTrace n keys →
      coefficient * (inputSize (connectedResidual (root n)) + 1) ^ degree < keys.length := by
  obtain ⟨n, positive, larger⟩ :=
    SatResolutionRestriction.polynomialVsExponential coefficient degree
  refine ⟨n, fun keys trace => ?_⟩
  have fit : inputSize (connectedResidual (root n)) + 1 ≤
      SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula (144 * n)) + 1 := by
    have bound := rootInputSize n
    have product := Nat.mul_le_mul
      (show 9 * (n + 1) ≤ 144 * n + 1 by omega)
      (show 9 * (n + 1) ≤ 144 * n + 1 by omega)
    rw [Nat.mul_mul_mul_comm] at product
    change 81 * ((n + 1) * (n + 1)) ≤ (144 * n + 1) * (144 * n + 1) at product
    rw [SatResolutionPigeonhole.inputSize]
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit degree))
    (Nat.lt_of_lt_of_le larger (exponentialKeys trace))

end ScanCache

#print axioms ScanCache.restrictRoot
#print axioms ScanCache.noUnitOrEmpty
#print axioms ScanCache.reachesAnchor
#print axioms ScanCache.connectedUnsat
#print axioms ScanCache.exponentialKeys

#print axioms ScanCache.noPolynomialKeyBound
