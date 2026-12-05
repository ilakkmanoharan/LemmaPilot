import SatLogWidth

namespace SatLogWidth

def checkCovered (f : CNF) (b : List Nat) : Bool :=
  f.all (fun c => c.all (fun l => b.contains l.1))

def checkOverlap (xs ys allowed : List Nat) : Bool :=
  xs.all (fun v => !ys.contains v || allowed.contains v)

theorem checkCovered_spec (f : CNF) (b : List Nat) :
    checkCovered f b = true ↔ covered f b := by
  simp [checkCovered, covered, List.all_eq_true]

theorem checkOverlap_spec (xs ys allowed : List Nat) :
    checkOverlap xs ys allowed = true ↔
      ∀ v ∈ xs, v ∈ ys → v ∈ allowed := by
  simp [checkOverlap, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro h v hx hy
    exact (h v hx).resolve_left (by simpa using hy)
  · intro h v hx
    by_cases hy : v ∈ ys
    · exact Or.inr (h v hx hy)
    · exact Or.inl (by simpa using hy)

def checkTree : Tree → Bool
  | .empty => true
  | .node b f l r =>
    checkCovered f b && checkTree l && checkTree r &&
      checkOverlap (support l) b (bag l) &&
      checkOverlap (support r) b (bag r) &&
      checkOverlap (support l) (support r) b

theorem checkTree_spec (t : Tree) : checkTree t = true ↔ valid t := by
  induction t with
  | empty => simp [checkTree, valid]
  | node b f l r il ir =>
    simp only [checkTree, valid, Bool.and_eq_true, checkCovered_spec, checkOverlap_spec,
      il, ir, and_assoc]

/-- Clause placement may reorder clauses, but must preserve the input
    clause multiset. The width cap counts bag entries, including repeats. -/
def checkDecomposition (f : CNF) (t : Tree) (cap : Nat) : Bool :=
  checkTree t && (formula t).isPerm f && decide (width t ≤ cap)

theorem checkDecomposition_spec (f : CNF) (t : Tree) (cap : Nat) :
    checkDecomposition f t cap = true ↔
      valid t ∧ (formula t).Perm f ∧ width t ≤ cap := by
  simp [checkDecomposition, checkTree_spec, List.isPerm_iff, and_assoc]

def checkedSAT (f : CNF) (t : Tree) (cap : Nat) : Option Bool :=
  if checkDecomposition f t cap then some (decideSAT t) else none

theorem checkedSAT_spec (f : CNF) (t : Tree) (cap : Nat) (answer : Bool)
    (h : checkedSAT f t cap = some answer) :
    valid t ∧ width t ≤ cap ∧ (answer = true ↔ ∃ m, holds f m) := by
  unfold checkedSAT at h
  split at h
  next hc =>
    have ⟨hv, hp, hw⟩ := (checkDecomposition_spec f t cap).mp hc
    have he : decideSAT t = answer := Option.some.inj h
    refine ⟨hv, hw, ?_⟩
    rw [← he, decideSAT_spec t hv]
    simp only [holds, hp.mem_iff]
  next => contradiction

def overlapKey (parent child : List Nat) (a : Assignment) : List Bool :=
  (child.filter (fun v => parent.contains v)).map a

theorem overlapKey_spec (parent child : List Nat) (a b : Assignment) :
    overlapKey parent child a = overlapKey parent child b ↔
      compatible parent child a b = true := by
  rw [compatible_spec]
  induction child with
  | nil => simp [overlapKey]
  | cons v vs ih =>
    by_cases h : v ∈ parent <;> simp [overlapKey, List.mem_cons, h] at ih ⊢

example : checkedSAT [[(1, true)], [(1, false)]] (exampleTree false) 1 = some false := by decide
example : checkedSAT [[(1, true)]] (exampleTree false) 1 = none := by decide
example : checkedSAT (formula (exampleTree false)) (exampleTree false) 0 = none := by decide
example : checkTree (.node [] [] (exampleTree true) (exampleTree false)) = false := by decide
example : checkTree (.node [] [[(1, true)]] .empty .empty) = false := by decide

#print axioms checkDecomposition_spec
#print axioms checkedSAT_spec
#print axioms overlapKey_spec

end SatLogWidth
