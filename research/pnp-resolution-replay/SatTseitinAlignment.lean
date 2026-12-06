import SatTseitinFibers

namespace SatTseitinAlignment

open SatTseitinCache

def exterior {V : Type} (inside : V → Bool) (edge : Edge V) : Bool :=
  !inside edge.1 && !inside edge.2

def visible {V : Type} (inside : V → Bool) (deleted : Edge V → Bool)
    (edge : Edge V) : Bool :=
  inside edge.1 && inside edge.2 && !deleted edge

/-- A labelled component already exposes all deletion bits except
those on edges whose two endpoints lie outside the component. -/
theorem labelledDeletionDetermined {V : Type} {graph : List (Edge V)}
    (inside : V → Bool) (a b : Edge V → Bool)
    (cutA : ∀ e ∈ graph, inside e.1 ≠ inside e.2 → a e = true)
    (cutB : ∀ e ∈ graph, inside e.1 ≠ inside e.2 → b e = true)
    (same : ∀ e ∈ graph, visible inside a e = visible inside b e)
    (hidden : ∀ e ∈ graph, exterior inside e = true → a e = b e) :
    ∀ e ∈ graph, a e = b e := by
  intro e mem
  have vis := same e mem
  have branchA := cutA e mem
  have branchB := cutB e mem
  have outside := hidden e mem
  cases h₁ : inside e.1 <;> cases h₂ : inside e.2 <;>
    cases ha : a e <;> cases hb : b e <;>
      simp_all [visible, exterior]

def hiddenBits {V : Type} (graph : List (Edge V)) (inside : V → Bool)
    (deleted : Edge V → Bool) : Fin (graph.filter (exterior inside)).length → Bool :=
  fun i => deleted ((graph.filter (exterior inside)).get i)

theorem hiddenEncodingSound {V : Type} {graph : List (Edge V)}
    (inside : V → Bool) (a b : Edge V → Bool)
    (cutA : ∀ e ∈ graph, inside e.1 ≠ inside e.2 → a e = true)
    (cutB : ∀ e ∈ graph, inside e.1 ≠ inside e.2 → b e = true)
    (same : ∀ e ∈ graph, visible inside a e = visible inside b e)
    (code : hiddenBits graph inside a = hiddenBits graph inside b) :
    ∀ e ∈ graph, a e = b e := by
  apply labelledDeletionDetermined inside a b cutA cutB same
  intro e mem hidden
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_filter.mpr ⟨mem, hidden⟩)
  have equal := congrFun code i
  change a ((graph.filter (exterior inside)).get i) =
    b ((graph.filter (exterior inside)).get i) at equal
  rw [hi] at equal
  exact equal

private theorem filterCountUnion {α : Type} (xs : List α) (p q r : α → Bool)
    (inclusion : ∀ a ∈ xs, p a = true → q a = true ∨ r a = true) :
    (xs.filter p).length ≤ (xs.filter q).length + (xs.filter r).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := inclusion a (by simp)
    have tail := ih (fun x hx => inclusion x (by simp [hx]))
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp_all <;> omega

/-- Extend an alignment of two residuals to a vertex permutation.
If an original edge survives in the visible component, the alignment
maps it to an original edge. Hence the one-sided defect can only
come from deleted edges or edges internal to the exterior. -/
theorem alignmentDefect {V : Type} (graph : List (Edge V)) (inside : V → Bool)
    (deleted preserved : Edge V → Bool)
    (cut : ∀ e ∈ graph, inside e.1 ≠ inside e.2 → deleted e = true)
    (aligned : ∀ e ∈ graph, visible inside deleted e = true → preserved e = true) :
    (graph.filter (fun e => !preserved e)).length ≤
      (graph.filter deleted).length + (graph.filter (exterior inside)).length := by
  apply filterCountUnion
  intro e mem lost
  have outside := cut e mem
  have maps := aligned e mem
  cases h₁ : inside e.1 <;> cases h₂ : inside e.2 <;>
    cases hd : deleted e <;> cases hp : preserved e <;>
      simp_all [visible, exterior]

/-- Edge expansion limits the exterior vertex count. Bounded degree
then limits the number of hidden deletion bits. The inequalities here
are scaled to allow fractional expansion constants. -/
theorem exteriorBitsFromExpansion {numerator denominator n k giant d hidden : Nat}
    (large : n < 2 * giant) {boundary : Nat}
    (expand : 2 * (n - giant) ≤ n → numerator * (n - giant) ≤ denominator * boundary)
    (boundaryBudget : boundary ≤ k) (degreeBudget : 2 * hidden ≤ d * (n - giant)) :
    numerator * (2 * hidden) ≤ d * (denominator * k) := by
  have outside := SatTseitinExpansion.outsideBudget large expand boundaryBudget
  calc
    numerator * (2 * hidden) ≤ numerator * (d * (n - giant)) :=
      Nat.mul_le_mul_left numerator degreeBudget
    _ = d * (numerator * (n - giant)) := by rw [Nat.mul_left_comm]
    _ ≤ d * (denominator * k) := Nat.mul_le_mul_left d outside

/-- For each vertex alignment the hidden deletion bits specify
at most one aligned class. Count that encoding by a product list. -/
theorem alignmentClassBound {Align : Type} {m : Nat}
    (allowed : List Align) (classes : List (Align × (Fin m → Bool)))
    (distinct : classes.Nodup) (valid : ∀ c ∈ classes, c.1 ∈ allowed) :
    classes.length ≤ allowed.length * 2 ^ m := by
  let words := SatResolutionDag.GuardFamily.assignments m
  let pool := allowed.flatMap fun p => words.map (p, ·)
  have subset : classes ⊆ pool := by
    intro c hc
    apply List.mem_flatMap.mpr
    exact ⟨c.1, valid c hc, List.mem_map.mpr
      ⟨c.2, SatTseitinFibers.assignmentsComplete c.2, rfl⟩⟩
  have count (ls : List Align) :
      (ls.flatMap (fun p => words.map (p, ·))).length = ls.length * 2 ^ m := by
    induction ls with
    | nil => simp
    | cons p tail ih =>
      simp [words, SatResolutionDag.GuardFamily.assignments_length, ← ih,
        List.flatMap_cons, List.length_append, Nat.add_mul, Nat.add_comm]
  exact Nat.le_trans (distinct.length_le_of_subset subset) (by simp [pool, count])

/-- Two adaptive histories split first on (0,1), then pick different
edges on each branch. Both end in the same signed-isomorphism class. -/
def fruchtLeftSteps : List FruchtLit :=
  [((0,1), false), ((5,10), true), ((8,9), true)]

def fruchtRightSteps : List FruchtLit :=
  [((0,1), true), ((3,9), true), ((10,11), false)]

def fruchtLabel (v : Nat) : Nat :=
  ([11,9,4,5,6,0,7,8,3,10,1,2][v]?).getD v

theorem fruchtLabelInjective :
    ∀ v w : Fin 12, fruchtLabel v.val = fruchtLabel w.val → v = w := by
  decide

def fruchtRename (l : FruchtLit) : FruchtLit :=
  let a := fruchtLabel l.1.1
  let b := fruchtLabel l.1.2
  ((min a b,max a b),l.2)

def litCode (l : FruchtLit) : Nat :=
  24 * l.1.1 + 2 * l.1.2 + l.2.toNat

private def insertOrdered {A : Type} (le : A → A → Bool) (x : A) : List A → List A
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertOrdered le x ys

private def orderBy {A : Type} (le : A → A → Bool) : List A → List A
  | [] => []
  | x :: xs => insertOrdered le x (orderBy le xs)

private theorem insertOrdered_perm {A : Type} (le : A → A → Bool) (x : A)
    (xs : List A) : (insertOrdered le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [insertOrdered]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

private theorem orderBy_perm {A : Type} (le : A → A → Bool) (xs : List A) :
    (orderBy le xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (insertOrdered_perm le x _).trans (ih.cons x)

def sortLiteralOrder (c : List FruchtLit) : List FruchtLit :=
  orderBy (fun a b => litCode a ≤ litCode b) c

def sortClauseOrder (f : FruchtCNF) : FruchtCNF :=
  orderBy (fun c d => !(List.lex (d.map litCode) (c.map litCode))) (f.map sortLiteralOrder)

def fruchtAfter (steps : List FruchtLit) : FruchtCNF :=
  steps.foldl cnfAssign (encode (frucht, [9]))

theorem fruchtDifferentCuts :
    fruchtLeftSteps.map Prod.fst ≠ fruchtRightSteps.map Prod.fst := by
  decide

theorem fruchtSameCanonicalResidual :
    sortClauseOrder ((fruchtAfter fruchtLeftSteps).map (List.map fruchtRename)) =
      sortClauseOrder (fruchtAfter fruchtRightSteps) := by
  decide

theorem fruchtSortedLiteralPerm (c : List FruchtLit) :
    (sortLiteralOrder c).Perm c := orderBy_perm _ _

theorem fruchtSortedClausePerm (f : FruchtCNF) :
    (sortClauseOrder f).Perm (f.map sortLiteralOrder) := orderBy_perm _ _

theorem fruchtNoPropagation (steps : List FruchtLit)
    (which : steps = fruchtLeftSteps ∨ steps = fruchtRightSteps) :
    (fruchtAfter (steps.take 1)).all (fun c => decide (2 ≤ c.length)) = true ∧
    (fruchtAfter (steps.take 2)).all (fun c => decide (2 ≤ c.length)) = true ∧
    (fruchtAfter steps).all (fun c => decide (2 ≤ c.length)) = true := by
  rcases which with rfl | rfl <;> decide

/-- Root rigidity does not quantitatively control near-automorphisms:
this permutation moves every vertex yet loses just two root edges. -/
theorem fruchtAlignmentDefect :
    (List.range 12).all (fun v => fruchtLabel v != v) = true ∧
    (frucht.filter (fun e => !frucht.contains (fruchtRename (e, false)).1)).length = 2 := by
  decide

def pathSurvives (steps : List FruchtLit) (tail : List Nat) : Prop :=
  (List.range 12).all ((0 :: tail).contains ·) = true ∧
  (SatTseitinGirth.walkEdges 0 tail).all (fun e =>
    let normalized := (min e.1 e.2,max e.1 e.2)
    frucht.contains normalized && !(steps.map Prod.fst).contains normalized) = true

/-- These path certificates visit all twelve surviving vertices.
Neither collision relies on discarding another component. -/
theorem fruchtConnectedPaths :
    pathSurvives fruchtLeftSteps [7,1,2,3,9,4,5,6,10,11,8] ∧
    pathSurvives fruchtRightSteps [6,10,5,4,3,2,1,7,11,8,9] := by
  unfold pathSurvives
  decide

#print axioms labelledDeletionDetermined
#print axioms alignmentDefect
#print axioms exteriorBitsFromExpansion
#print axioms alignmentClassBound
#print axioms fruchtSameCanonicalResidual
#print axioms fruchtConnectedPaths
#print axioms fruchtAlignmentDefect

end SatTseitinAlignment
