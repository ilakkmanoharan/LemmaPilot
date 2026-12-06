import ScanRename

namespace AsymmetricScan
open SatNeuralCache

inductive Node (n : Nat) where
  | base (v : Var n)
  | leaf (i : Fin n) (side : Bool) (j : Nat)
  deriving DecidableEq

abbrev Lit (n : Nat) := Node n × Bool
abbrev Clause (n : Nat) := List (Lit n)

def endpoint {n : Nat} (i : Fin n) (side : Bool) : Var n :=
  if side then .right i else .left i

def tagDegree {n : Nat} (i : Fin n) (side : Bool) : Nat :=
  2 * i.val + if side then 4 else 3

def leafClause {n : Nat} (i : Fin n) (side : Bool) (j : Nat) : Clause n :=
  [(.base (endpoint i side), false), (.leaf i side j, true)]

def fan {n : Nat} (i : Fin n) (side : Bool) : List (Clause n) :=
  (List.range (tagDegree i side)).map (leafClause i side)

def link {n : Nat} (i : Fin n) (side : Bool) : Clause n :=
  [(.base (endpoint i side), true), (.base (.shared i), true), (.base .conflictA, true)]

def tags (n : Nat) : List (Clause n) :=
  (List.finRange n).flatMap fun i => [link i false, link i true] ++ (fan i false ++ fan i true)

def tagged {n : Nat} (s : State n) : List (Clause n) :=
  (ScanCache.connectedResidual s).map (ScanRename.rename Node.base) ++ tags n

theorem width {n : Nat} (s : State n) {c : Clause n} (h : c ∈ tagged s) :
    2 ≤ c.length ∧ c.length ≤ 3 := by
  rcases List.mem_append.mp h with old | new
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp old
    simpa [ScanRename.rename] using ScanCache.noUnitOrEmpty s hd
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp new
    rcases List.mem_append.mp hi with links | fans
    · simp at links
      rcases links with rfl | rfl <;> simp [link]
    · rcases List.mem_append.mp fans with hf | ht
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        simp [leafClause]
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
        simp [leafClause]

/-- Tags stay joined to the core even when their endpoint does not
occur in the selected marker. Each leaf shares its tagged endpoint
with a ternary link, and the link shares conflictA with the anchor. -/
theorem leafTouchesGadget {n : Nat} (s : State n) (i : Fin n) (side : Bool)
    (j : Nat) (hj : j < tagDegree i side) :
    (leafClause i side j ∈ tagged s ∧ link i side ∈ tagged s) ∧
    ((.base (endpoint i side), true) ∈ link i side ∧
      (.base (endpoint i side), false) ∈ leafClause i side j ∧
      (.base .conflictA, true) ∈ link i side) := by
  have localMem {c : Clause n}
      (hc : c ∈ [link i false, link i true] ++ (fan i false ++ fan i true)) :
      c ∈ tagged s :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩))
  have hf : leafClause i side j ∈ fan i side :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  refine ⟨⟨localMem ?_, localMem ?_⟩, by simp [link, leafClause]⟩
  · cases side
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hf)))
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hf)))
  · cases side <;> simp

theorem tagDegree_injective {n : Nat} {i k : Fin n} {a b : Bool}
    (eq : tagDegree i a = tagDegree k b) : i = k ∧ a = b := by
  cases a <;> cases b <;> simp [tagDegree] at eq ⊢ <;>
    first | exact Fin.ext (by omega) | omega

/-- The endpoint profile has the negative occurrence count and a flag
for a positive occurrence in a binary clause. The profile-recovery
step from an arbitrary CNF renaming is outside this lemma. -/
def profile {n : Nat} (s : State n) (i : Fin n) (side : Bool) : Nat × Bool :=
  (tagDegree i side, s i == some side)

theorem profilesDetermineState {n : Nat} {s t : State n}
    (align : Fin n → Bool → Fin n × Bool)
    (preserved : ∀ i b, profile s i b = profile t (align i b).1 (align i b).2) :
    s = t := by
  have bitEq (i : Fin n) (b : Bool) : (s i == some b) = (t i == some b) := by
    have h := preserved i b
    have ids := tagDegree_injective (congrArg Prod.fst h)
    simpa [profile, ← ids.1, ← ids.2] using congrArg Prod.snd h
  funext i
  have no := bitEq i false
  have yes := bitEq i true
  cases hs : s i <;> cases ht : t i <;>
    simp_all <;> rename_i b <;> cases b <;> simp_all

end AsymmetricScan

#print axioms AsymmetricScan.width
#print axioms AsymmetricScan.leafTouchesGadget
#print axioms AsymmetricScan.tagDegree_injective

#print axioms AsymmetricScan.profilesDetermineState
