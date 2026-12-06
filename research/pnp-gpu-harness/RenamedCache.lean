import AsymmetricScan

namespace RenamedCache

open SatNeuralCache AsymmetricScan
abbrev CNF (n : Nat) := List (AsymmetricScan.Clause n)

def negDegree {n : Nat} (f : CNF n) (v : Node n) : Nat :=
  f.countP (fun c => decide ((v, false) ∈ c))

def binaryPositive {n : Nat} (f : CNF n) (v : Node n) : Bool :=
  f.any (fun c => c.length == 2 && decide ((v, true) ∈ c))

structure Renaming (n : Nat) where
  toFun : Node n → Node n
  invFun : Node n → Node n
  leftInv : ∀ v, invFun (toFun v) = v
  rightInv : ∀ v, toFun (invFun v) = v

theorem Renaming.injective {n : Nat} (r : Renaming n) {v w : Node n}
    (h : r.toFun v = r.toFun w) : v = w := by
  simpa only [r.leftInv] using congrArg r.invFun h

/-- Clause and literal order are both irrelevant. The same variable map
is applied to every clause, and polarity is preserved. -/
inductive ClausePerms {n : Nat} : CNF n → CNF n → Prop
  | nil : ClausePerms [] []
  | cons {c d f g} : List.Perm c d → ClausePerms f g → ClausePerms (c :: f) (d :: g)

def Renames {n : Nat} (r : Renaming n) (f g : CNF n) : Prop :=
  ∃ aligned, ((f.map (ScanRename.rename r.toFun)).Perm aligned) ∧
    ClausePerms aligned g

private theorem memRename {n : Nat} (r : Renaming n)
    (c : AsymmetricScan.Clause n) (v : Node n) (b : Bool) :
    (r.toFun v, b) ∈ ScanRename.rename r.toFun c ↔ (v, b) ∈ c := by
  unfold ScanRename.rename
  constructor
  · intro renamed
    obtain ⟨⟨w, sign⟩, mem, eq⟩ := List.mem_map.mp renamed
    have h := Prod.mk.inj eq
    have same : w = v := r.injective h.1
    have polarity : sign = b := h.2
    subst w
    subst sign
    exact mem
  · intro mem
    exact List.mem_map.mpr ⟨(v, b), mem, rfl⟩

private theorem sameDecision {p q : Prop} [Decidable p] [Decidable q]
    (equiv : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · exact (decide_eq_true hp).trans (decide_eq_true (equiv.mp hp)).symm
  · exact (decide_eq_false hp).trans (decide_eq_false (fun hq => hp (equiv.mpr hq))).symm

theorem preservesProfile {n : Nat} {f g : CNF n} {r : Renaming n}
    (h : Renames r f g) (v : Node n) :
    negDegree f v = negDegree g (r.toFun v) ∧
      binaryPositive f v = binaryPositive g (r.toFun v) := by
  obtain ⟨aligned, outer, inner⟩ := h
  have localNeg (c : AsymmetricScan.Clause n) :=
    sameDecision (memRename r c v false)
  have localPos (c : AsymmetricScan.Clause n) :
      ((ScanRename.rename r.toFun c).length == 2 &&
        decide ((r.toFun v, true) ∈ ScanRename.rename r.toFun c)) =
      (c.length == 2 && decide ((v, true) ∈ c)) := by
    rw [sameDecision (memRename r c v true)]
    simp [ScanRename.rename]
  have innerNeg : negDegree aligned (r.toFun v) = negDegree g (r.toFun v) := by
    clear outer
    induction inner with
    | nil => rfl
    | cons p _ ih =>
      have mem := p.mem_iff (a := (r.toFun v, false))
      simp only [negDegree, List.countP_cons] at ih ⊢
      rw [ih, sameDecision mem]
  have innerPos : binaryPositive aligned (r.toFun v) = binaryPositive g (r.toFun v) := by
    clear outer innerNeg
    induction inner with
    | nil => rfl
    | cons p _ ih =>
      have mem := p.mem_iff (a := (r.toFun v, true))
      simp only [binaryPositive, List.any_cons] at ih ⊢
      rw [ih, p.length_eq, sameDecision mem]
  have mapNeg : negDegree (f.map (ScanRename.rename r.toFun)) (r.toFun v) =
      negDegree f v := by
    simp only [negDegree, List.countP_map, Function.comp_def, localNeg]
  have mapPos : binaryPositive (f.map (ScanRename.rename r.toFun)) (r.toFun v) =
      binaryPositive f v := by
    simp only [binaryPositive, List.any_map, Function.comp_def, localPos]
  exact ⟨mapNeg.symm.trans ((outer.countP_eq _).trans innerNeg),
    mapPos.symm.trans (outer.any_eq.trans innerPos)⟩

private def endNode {n : Nat} (i : Fin n) (side : Bool) : Node n :=
  .base (endpoint i side)

private theorem endEq {n : Nat} {i j : Fin n} {a b : Bool} :
    endNode i a = endNode j b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [endNode, endpoint]

private theorem oneSum {n : Nat} (i : Fin n) (k : Fin n → Nat) :
    ((List.finRange n).map fun j => if i = j then k j else 0).sum = k i := by
  have aux (xs : List (Fin n)) (hn : xs.Nodup) :
      (xs.map fun j => if i = j then k j else 0).sum = if i ∈ xs then k i else 0 := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have hh := List.nodup_cons.mp hn
      rw [List.map_cons, List.sum_cons, ih hh.2]
      by_cases eq : j = i
      · subst j
        simp [hh.1]
      · by_cases mem : i ∈ xs <;> simp [Ne.symm eq, mem]
  simpa using aux (List.finRange n) (List.nodup_finRange n)

private theorem fanDegree {n : Nat} (i : Fin n) (side : Bool) (v : Node n) :
    negDegree (fan i side) v = if endNode i side = v then tagDegree i side else 0 := by
  classical
  by_cases e : endNode i side = v
  · subst v
    have full : negDegree (fan i side) (endNode i side) = (fan i side).length := by
      apply List.countP_eq_length.mpr
      intro c hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      simp [leafClause, endNode]
    simpa [fan] using full
  · rw [if_neg e]
    apply List.countP_eq_zero.mpr
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    simpa [leafClause, endNode, List.contains_iff_mem, eq_comm] using e

private theorem taggedDegree {n : Nat} (v : Node n) :
    negDegree (tags n) v =
      ((List.finRange n).map fun j =>
        (if endNode j false = v then tagDegree j false else 0) +
        (if endNode j true = v then tagDegree j true else 0)).sum := by
  simp only [tags, negDegree, List.countP_flatMap, Function.comp_def, List.countP_append]
  congr 1
  apply List.map_congr_left
  intro j _
  have f := fanDegree j false v
  have t := fanDegree j true v
  simp only [negDegree] at f t
  simp [link, f, t]

private theorem blockDegree {n : Nat} (s : State n) (i : Fin n) (v : Node n) :
    negDegree ((block i (s i)).map (ScanRename.rename Node.base)) v =
      if Node.base (.selector i) = v ∧ s i = none then 1 else 0 := by
  classical
  cases h : s i with
  | none =>
    simp [negDegree, block, ScanRename.rename, marker, pos, neg, List.countP_cons, eq_comm]
  | some b =>
    cases b <;> simp [negDegree, block, ScanRename.rename, marker, pos]

private theorem baseDegree {n : Nat} (s : State n) (v : Node n) :
    negDegree ((ScanCache.connectedResidual s).map (ScanRename.rename Node.base)) v =
      ((List.finRange n).map fun i =>
        if Node.base (.selector i) = v ∧ s i = none then 1 else 0).sum +
      (if Node.base .conflictA = v then 2 else 0) +
      (if Node.base .conflictB = v then 2 else 0) := by
  classical
  have bridgeZero : negDegree (((List.finRange n).map ScanCache.bridge).map
      (ScanRename.rename Node.base)) v = 0 := by
    apply List.countP_eq_zero.mpr
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    simp [ScanCache.bridge, ScanRename.rename, pos]
  have center : negDegree ((core n).map (ScanRename.rename Node.base)) v =
      (if Node.base .conflictA = v then 2 else 0) +
      (if Node.base .conflictB = v then 2 else 0) := by
    cases v with
    | leaf i b j => simp [core, negDegree, ScanRename.rename, pos, neg]
    | base v => cases v <;> simp [core, negDegree, ScanRename.rename, pos, neg]
  have adj (f g : CNF n) : negDegree (f ++ g) v = negDegree f v + negDegree g v :=
    List.countP_append
  simp only [ScanCache.connectedResidual, residual, List.map_append, adj, bridgeZero,
    Nat.add_zero, center, List.map_flatMap]
  rw [Nat.add_assoc]
  congr 2
  simp only [negDegree, List.countP_flatMap, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact blockDegree s i v


@[simp] private theorem sumMapZero {α : Type} (xs : List α) :
    (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs <;> simp_all

theorem endpointDegree {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    negDegree (tagged s) (endNode i b) = tagDegree i b := by
  change negDegree _ _ = _
  rw [show negDegree (tagged s) (endNode i b) = negDegree
    ((ScanCache.connectedResidual s).map (ScanRename.rename Node.base)) (endNode i b) +
    negDegree (tags n) (endNode i b) by simp [negDegree, tagged], baseDegree, taggedDegree]
  cases b <;> simp [endNode, endpoint, oneSum, eq_comm]

theorem largeDegreeEndpoint {n : Nat} (s : State n) (v : Node n)
    (large : 3 ≤ negDegree (tagged s) v) : ∃ i b, v = endNode i b := by
  classical
  apply Classical.byContradiction
  intro contra
  have missing (i : Fin n) (b : Bool) : v ≠ endNode i b :=
    fun eq => contra ⟨i, b, eq⟩
  have noTags : negDegree (tags n) v = 0 := by
    rw [taggedDegree]
    simp [fun i => Ne.symm (missing i false), fun i => Ne.symm (missing i true)]
  simp only [tagged, negDegree, List.countP_append] at large
  change 3 ≤ negDegree _ v + negDegree (tags n) v at large
  rw [noTags, Nat.add_zero, baseDegree] at large
  cases v with
  | leaf i b j => simp at large
  | base v =>
    cases v with
    | left i => exact missing i false (by rfl)
    | right i => exact missing i true (by rfl)
    | shared i => simp at large
    | conflictA => simp at large
    | conflictB => simp at large
    | selector i =>
      have eq : (fun j : Fin n => if Node.base (.selector j) = Node.base (.selector i) ∧
          s j = none then (1 : Nat) else 0) =
          (fun j => if i = j then (if s j = none then 1 else 0) else 0) := by
        funext j
        by_cases h : i = j <;> simp [h, eq_comm]
      rw [eq, oneSum] at large
      by_cases h : s i = none <;> simp [h] at large

theorem endpointBinary {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    binaryPositive (tagged s) (endNode i b) = true ↔ s i = some b := by
  simp only [binaryPositive, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨c, hc, width, mem⟩
    rcases List.mem_append.mp hc with old | new
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp old
      simp only [ScanRename.rename, List.length_map] at width
      rcases List.mem_append.mp hd with inner | bridgeMem
      · rcases List.mem_append.mp inner with blockMem | coreMem
        · obtain ⟨j, _, localMem⟩ := List.mem_flatMap.mp blockMem
          cases h : s j with
          | none =>
            simp [block, h] at localMem
            rcases localMem with rfl | rfl <;> simp [marker] at width
          | some a =>
            have eq : d = marker j a := by simpa [block, h] using localMem
            subst d
            cases a <;> cases b <;>
              simp [ScanRename.rename, marker, pos, endNode, endpoint] at mem <;>
              simpa [mem] using h
        · simp [core] at coreMem
          rcases coreMem with rfl | rfl | rfl | rfl <;> cases b <;>
            simp [ScanRename.rename, endNode, endpoint, pos, neg] at mem
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp bridgeMem
        cases b <;> simp [ScanRename.rename, ScanCache.bridge, endNode, endpoint, pos] at mem
    · obtain ⟨j, _, localMem⟩ := List.mem_flatMap.mp new
      rcases List.mem_append.mp localMem with links | fans
      · simp at links
        rcases links with rfl | rfl <;> simp [link] at width
      · rcases List.mem_append.mp fans with fa | fb
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp fa
          simp [leafClause, endNode] at mem
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp fb
          simp [leafClause, endNode] at mem
  · intro h
    refine ⟨ScanRename.rename Node.base (marker i b), ?_, by simp [ScanRename.rename, marker], ?_⟩
    · apply List.mem_append.mpr
      left
      apply List.mem_map.mpr
      exact ⟨marker i b, List.mem_append.mpr (.inl ((markerMem s i b).mpr h)), rfl⟩
    · cases b <;> simp [ScanRename.rename, marker, pos, endNode, endpoint]

theorem alignedStates {n : Nat} {s t : State n} {key : CNF n}
    {a b : Renaming n} (left : Renames a (tagged s) key)
    (right : Renames b (tagged t) key) : s = t := by
  classical
  have align (i : Fin n) (side : Bool) :
      ∃ (pair : Fin n × Bool), profile s i side = profile t pair.1 pair.2 := by
    let w := b.invFun (a.toFun (endNode i side))
    have first := preservesProfile left (endNode i side)
    have second := preservesProfile right w
    have same : b.toFun w = a.toFun (endNode i side) := b.rightInv _
    rw [same] at second
    have degree := first.1.trans second.1.symm
    have flag := first.2.trans second.2.symm
    have large : 3 ≤ negDegree (tagged t) w := by
      rw [← degree, endpointDegree]
      cases side <;> simp [tagDegree] <;> omega
    obtain ⟨j, bit, eq⟩ := largeDegreeEndpoint t w large
    rw [eq, endpointDegree, endpointDegree] at degree
    rw [eq] at flag
    refine ⟨(j, bit), Prod.ext degree ?_⟩
    change (s i == some side) = (t j == some bit)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← endpointBinary, ← endpointBinary, flag]
  exact profilesDetermineState (fun i side => Classical.choose (align i side))
    (fun i side => Classical.choose_spec (align i side))

/-- Each selector adds two links and two fans of linear length. -/
theorem taggedRootClauseCount {n : Nat} :
    (tagged (root n)).length ≤ 3 * n + 4 + n * (4 * n + 9) := by
  let group := fun i : Fin n => [link i false, link i true] ++ (fan i false ++ fan i true)
  have size (xs : List (Fin n)) :
      (xs.flatMap group).length ≤ xs.length * (4 * n + 9) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have head : (group i).length ≤ 4 * n + 9 := by
        have hi := i.isLt
        simp [group, fan, tagDegree]
        omega
      simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add head ih
  have bound := size (List.finRange n)
  simpa [tagged, tags, group, ScanCache.rootClauseCount] using
    Nat.add_le_add_left bound (3 * n + 4)

def HasKey {n : Nat} (keys : List (CNF n)) (s : State n) : Prop :=
  ∃ key ∈ keys, ∃ r, Renames r (tagged s) key

/-- The trace records a representative for the root and for both children
of a fresh selector expansion, including the final selector frontier. -/
structure Trace (n : Nat) (keys : List (CNF n)) : Prop where
  initial : HasKey keys (root n)
  next : ∀ s, HasKey keys s → (∃ i, s i = none) →
    ∃ i, s i = none ∧ HasKey keys (setBit s i false) ∧ HasKey keys (setBit s i true)

theorem exponentialRenamedKeys {n : Nat} {keys : List (CNF n)}
    (trace : Trace n keys) : 2 ^ n ≤ keys.length := by
  classical
  let all := SatResolutionDag.GuardFamily.assignments n
  have has (bits : Fin n → Bool) : HasKey keys (complete bits) :=
    reachesUnderPolicy trace.initial trace.next bits
  let key := fun bits => Classical.choose (has bits)
  have unique : (all.map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (SatResolutionDag.GuardFamily.assignments_nodup n)).imp
    intro a b ne eq
    have ha := (Classical.choose_spec (has a)).2
    have hb := (Classical.choose_spec (has b)).2
    change (∃ r, Renames r (tagged (complete a)) (key a)) at ha
    change (∃ r, Renames r (tagged (complete b)) (key b)) at hb
    rw [eq] at ha
    obtain ⟨_, ra⟩ := ha
    obtain ⟨_, rb⟩ := hb
    exact ne (funext fun i => Option.some.inj (congrFun (alignedStates ra rb) i))
  have subset : all.map key ⊆ keys := by
    intro f hf
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hf
    exact (Classical.choose_spec (has bits)).1
  simpa [all, SatResolutionDag.GuardFamily.assignments_length] using
    unique.length_le_of_subset subset

end RenamedCache

#print axioms RenamedCache.preservesProfile

#print axioms RenamedCache.alignedStates
#print axioms RenamedCache.exponentialRenamedKeys

#print axioms RenamedCache.taggedRootClauseCount
