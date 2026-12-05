import SatResolutionCritical

namespace SatResolutionRestriction

open SatResolutionCritical (Edge PositiveClause Critical Hits RestrictedHits restrictEdges)

def insertIndex (atIndex x : Nat) : Nat := if x < atIndex then x else x + 1
def deleteIndex (atIndex x : Nat) : Nat := if x < atIndex then x else x - 1

private theorem insert_ne (atIndex x : Nat) : insertIndex atIndex x ≠ atIndex := by
  unfold insertIndex
  split <;> omega

private theorem delete_insert (atIndex x : Nat) :
    deleteIndex atIndex (insertIndex atIndex x) = x := by
  unfold insertIndex deleteIndex
  split <;> (first | rfl | split <;> omega)

private theorem insert_delete {atIndex x : Nat} (ne : x ≠ atIndex) :
    insertIndex atIndex (deleteIndex atIndex x) = x := by
  unfold insertIndex deleteIndex
  split <;> (first | rfl | split <;> omega)

private theorem insert_lt {atIndex x n : Nat} (hx : x < n) :
    insertIndex atIndex x < n + 1 := by
  unfold insertIndex
  split <;> omega

private theorem delete_lt {atIndex x n : Nat} (hx : x < n + 1)
    (hc : atIndex < n + 1) (ne : x ≠ atIndex) : deleteIndex atIndex x < n := by
  unfold deleteIndex
  split <;> omega

/-- Lift a placement on the smaller grid by occupying the deleted hole
    with the deleted pigeon. -/
def lift (n row column : Nat) (place : Nat → Nat) (p : Nat) : Nat :=
  if p = row then column
  else if place (deleteIndex row p) < n then insertIndex column (place (deleteIndex row p))
  else n + 1

theorem liftCritical {n row column omitted : Nat} {place : Nat → Nat}
    (rBound : row ≤ n + 1) (hBound : column < n + 1)
    (small : Critical n omitted place) :
    Critical (n + 1) (insertIndex row omitted) (lift n row column place) := by
  have iBound : insertIndex row omitted ≤ n + 1 :=
    Nat.le_of_lt_succ (insert_lt (Nat.lt_succ_of_le small.omittedInRange))
  refine ⟨iBound, by simp [lift, insert_ne, delete_insert, small.omittedAt], ?_, ?_, ?_⟩
  · intro p hp notOmitted
    by_cases isRow : p = row
    · simpa [lift, isRow] using hBound
    · have bound : deleteIndex row p ≤ n :=
        Nat.le_of_lt_succ (delete_lt (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le rBound) isRow)
      have ne : deleteIndex row p ≠ omitted := fun h =>
        notOmitted ((insert_delete isRow).symm.trans (congrArg (insertIndex row) h))
      have filled := small.placed _ bound ne
      simpa [lift, isRow, filled] using insert_lt (atIndex := column) filled
  · intro p hp q hq pNo qNo same
    by_cases pr : p = row <;> by_cases qr : q = row
    · exact pr.trans qr.symm
    · have qb : deleteIndex row q ≤ n :=
        Nat.le_of_lt_succ (delete_lt (Nat.lt_succ_of_le hq) (Nat.lt_succ_of_le rBound) qr)
      have qne : deleteIndex row q ≠ omitted := fun h =>
        qNo ((insert_delete qr).symm.trans (congrArg (insertIndex row) h))
      have value := small.placed _ qb qne
      simp [lift, pr, qr, value] at same
      exact False.elim (insert_ne column _ same.symm)
    · have pb : deleteIndex row p ≤ n :=
        Nat.le_of_lt_succ (delete_lt (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le rBound) pr)
      have pne : deleteIndex row p ≠ omitted := fun h =>
        pNo ((insert_delete pr).symm.trans (congrArg (insertIndex row) h))
      have value := small.placed _ pb pne
      simp [lift, pr, qr, value] at same
      exact False.elim (insert_ne column _ same)
    · have pb : deleteIndex row p ≤ n :=
        Nat.le_of_lt_succ (delete_lt (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le rBound) pr)
      have qb : deleteIndex row q ≤ n :=
        Nat.le_of_lt_succ (delete_lt (Nat.lt_succ_of_le hq) (Nat.lt_succ_of_le rBound) qr)
      have pne : deleteIndex row p ≠ omitted := fun h =>
        pNo ((insert_delete pr).symm.trans (congrArg (insertIndex row) h))
      have qne : deleteIndex row q ≠ omitted := fun h =>
        qNo ((insert_delete qr).symm.trans (congrArg (insertIndex row) h))
      have hpVal := small.placed _ pb pne
      have hqVal := small.placed _ qb qne
      simp [lift, pr, qr, hpVal, hqVal] at same
      have sameSmall := congrArg (deleteIndex column) same
      simp only [delete_insert] at sameSmall
      have pq := small.injective _ pb _ qb pne qne sameSmall
      simpa [insert_delete pr, insert_delete qr] using congrArg (insertIndex row) pq
  · intro h hh
    by_cases eq : h = column
    · exact ⟨row, rBound, Ne.symm (insert_ne row omitted), by simp [lift, eq]⟩
    · have smallHole := delete_lt hh hBound eq
      obtain ⟨p, hp, ne, occupied⟩ := small.onto _ smallHole
      refine ⟨insertIndex row p, Nat.le_of_lt_succ (insert_lt (Nat.lt_succ_of_le hp)),
        fun same => ne (by simpa [delete_insert] using congrArg (deleteIndex row) same), ?_⟩
      simp [lift, insert_ne, delete_insert, occupied, smallHole, insert_delete eq]

def reduceEdge (row column : Nat) (e : Edge) : Edge :=
  (deleteIndex row e.1, deleteIndex column e.2)

def reduce (row column : Nat) : Option PositiveClause → Option PositiveClause
  | none => none
  | some c => (restrictEdges row column c).map (List.map (reduceEdge row column))

def WellFormed (n : Nat) (c : Option PositiveClause) : Prop :=
  ∀ edges, c = some edges → ∀ e ∈ edges, e.1 ≤ n ∧ e.2 < n

theorem reduceWellFormed {n row column : Nat} (rBound : row ≤ n + 1)
    (hBound : column < n + 1) {c : Option PositiveClause} (good : WellFormed (n + 1) c) :
    WellFormed n (reduce row column c) := by
  cases c with
  | none => simp [WellFormed, reduce]
  | some old =>
      intro edges eq e he
      by_cases present : (row, column) ∈ old
      · simp [reduce, restrictEdges, present] at eq
      · simp [reduce, restrictEdges, present] at eq
        subst edges
        obtain ⟨⟨p,h⟩, survives, rfl⟩ := List.mem_map.mp he
        obtain ⟨mem, away⟩ := List.mem_filter.mp survives
        have ⟨pNe, hNe⟩ : p ≠ row ∧ h ≠ column := by simpa using away
        have ⟨hp, hh⟩ := good old rfl _ mem
        exact ⟨Nat.le_of_lt_succ (delete_lt (Nat.lt_succ_of_le hp)
          (Nat.lt_succ_of_le rBound) pNe), delete_lt hh hBound hNe⟩

theorem reduceTruth {n row column omitted : Nat} {place : Nat → Nat}
    (rBound : row ≤ n + 1) (hBound : column < n + 1) (small : Critical n omitted place)
    {c : Option PositiveClause} (good : WellFormed (n + 1) c) :
    RestrictedHits n place (reduce row column c) ↔
      RestrictedHits (n + 1) (lift n row column place) c := by
  cases c with
  | none => rfl
  | some old =>
      have critical := liftCritical rBound hBound small
      have truth := SatResolutionCritical.restrictEdges_correct critical rBound hBound
        (by simp [lift]) (fun e he => (good old rfl e he).1)
      change _ ↔ Hits (n + 1) (lift n row column place) old
      rw [← truth]
      by_cases present : (row, column) ∈ old
      · simp [reduce, restrictEdges, present, RestrictedHits]
      · simp only [reduce, restrictEdges, if_neg present, Option.map_some, RestrictedHits]
        constructor
        · rintro ⟨e, he, inHole, placed⟩
          obtain ⟨⟨p,h⟩, stays, rfl⟩ := List.mem_map.mp he
          obtain ⟨mem, away⟩ := List.mem_filter.mp stays
          have ⟨pNe, hNe⟩ : p ≠ row ∧ h ≠ column := by simpa using away
          have hole := (good old rfl _ mem).2
          exact ⟨(p, h), stays, hole, by
            change deleteIndex column h < n at inHole
            change place (deleteIndex row p) = deleteIndex column h at placed
            simp [lift, pNe, placed, inHole, insert_delete hNe]⟩
        · rintro ⟨⟨p,h⟩, stays, inHole, placed⟩
          obtain ⟨_, away⟩ := List.mem_filter.mp stays
          have ⟨pNe, hNe⟩ : p ≠ row ∧ h ≠ column := by simpa using away
          have smallHole := delete_lt inHole hBound hNe
          refine ⟨reduceEdge row column (p, h), List.mem_map.mpr ⟨_, stays, rfl⟩, smallHole, ?_⟩
          have filled : place (deleteIndex row p) < n := by
            by_cases filled : place (deleteIndex row p) < n
            · exact filled
            · have eq : n + 1 = h := by simpa [lift, pNe, filled] using placed
              omega
          have eq : insertIndex column (place (deleteIndex row p)) = h := by
            simpa [lift, pNe, filled] using placed
          simpa [reduceEdge, delete_insert] using congrArg (deleteIndex column) eq

abbrev Lines := List (Option PositiveClause)

def Inference (n : Nat) (parents : Lines) (c : Option PositiveClause) : Prop :=
  ∀ i place, Critical n i place →
    (∀ p ∈ parents, RestrictedHits n place p) → RestrictedHits n place c

/-- In reverse topological order, a node may cite up to the specified number of previously
    available clauses. An always true clause is stored as none. -/
inductive DagWith (arity n : Nat) (base : Lines) : Lines → Prop
  | nil : DagWith arity n base []
  | addMany {lines parents : Lines} {c : Option PositiveClause} :
      DagWith arity n base lines → parents ⊆ lines ++ base → parents.length ≤ arity →
      Inference n parents c → DagWith arity n base (c :: lines)

abbrev Dag := DagWith 3

theorem Dag.add {n : Nat} {base lines : Lines} {p q c : Option PositiveClause}
    (prior : Dag n base lines) (hp : p ∈ lines ++ base) (hq : q ∈ lines ++ base)
    (step : ∀ i place, Critical n i place →
      RestrictedHits n place p → RestrictedHits n place q → RestrictedHits n place c) :
    Dag n base (c :: lines) := by
  refine .addMany (parents := [p, q]) prior ?_ (by simp) ?_
  · intro d hd
    rcases (show d = p ∨ d = q by simpa using hd) with rfl | rfl
    · exact hp
    · exact hq
  · intro i place critical holds
    exact step i place critical (holds p (by simp)) (holds q (by simp))

theorem restrictDag {arity n row column : Nat} (rBound : row ≤ n + 1) (hBound : column < n + 1)
    {base lines : Lines} (proof : DagWith arity (n + 1) base lines)
    (wf : ∀ c ∈ lines ++ base, WellFormed (n + 1) c) :
    DagWith arity n (base.map (reduce row column)) (lines.map (reduce row column)) ∧
      ∀ c ∈ (lines.map (reduce row column)) ++ (base.map (reduce row column)), WellFormed n c := by
  constructor
  · induction proof with
    | nil => exact .nil
    | @addMany lines parents c prior available arity step ih =>
        have tail : ∀ d ∈ lines ++ base, WellFormed (n + 1) d :=
          fun d hd => wf d (List.mem_cons_of_mem _ hd)
        refine .addMany (parents := parents.map (reduce row column)) (ih tail) ?_
          (by simpa using arity) ?_
        · intro d hd
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
          rw [← List.map_append]
          exact List.mem_map.mpr ⟨p, available hp, rfl⟩
        · intro omitted place small trueParents
          apply (reduceTruth rBound hBound small (wf c List.mem_cons_self)).mpr
          apply step _ _ (liftCritical rBound hBound small)
          intro p hp
          exact (reduceTruth rBound hBound small (tail p (available hp))).mp
            (trueParents _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro c hc
    rw [← List.map_append] at hc
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hc
    exact reduceWellFormed rBound hBound (wf old hOld)

inductive Plan : Nat → Nat → Type
  | nil (n : Nat) : Plan n n
  | matchPair {n m : Nat} (row column : Nat) (rBound : row ≤ n + 1)
      (hBound : column < n + 1) (later : Plan n m) : Plan (n + 1) m

def Plan.apply {n m : Nat} (plan : Plan n m) (c : Option PositiveClause) :
    Option PositiveClause :=
  match plan with
  | .nil _ => c
  | .matchPair row column _ _ later => later.apply (reduce row column c)

theorem restrictRepeated {arity n m : Nat} (plan : Plan n m) {base lines : Lines}
    (proof : DagWith arity n base lines) (wf : ∀ c ∈ lines ++ base, WellFormed n c) :
    DagWith arity m (base.map plan.apply) (lines.map plan.apply) ∧
      ∀ c ∈ (lines.map plan.apply) ++ (base.map plan.apply), WellFormed m c := by
  induction plan generalizing base lines with
  | nil n => simpa [Plan.apply] using And.intro proof wf
  | matchPair row column rBound hBound later ih =>
      obtain ⟨smaller, good⟩ := restrictDag rBound hBound proof wf
      simpa [Plan.apply, List.map_map, Function.comp_def] using ih smaller good

theorem Plan.empty {n m : Nat} (plan : Plan n m) : plan.apply (some []) = some [] := by
  induction plan with
  | nil => rfl
  | matchPair row column rBound hBound later ih =>
      simpa [Plan.apply, reduce, restrictEdges] using ih

theorem restrictRefutation {arity n m : Nat} (plan : Plan n m) {base lines : Lines}
    (proof : DagWith arity n base lines) (wf : ∀ c ∈ lines ++ base, WellFormed n c)
    (empty : some [] ∈ lines ++ base) :
    DagWith arity m (base.map plan.apply) (lines.map plan.apply) ∧
      some [] ∈ (lines.map plan.apply) ++ (base.map plan.apply) := by
  refine ⟨(restrictRepeated plan proof wf).1, ?_⟩
  rw [← List.map_append]
  exact List.mem_map.mpr ⟨some [], empty, plan.empty⟩

open SatResolutionCache (Clause CNF)
open SatResolutionCritical (expand expandLiteral)
open SatResolutionSlice (PureTrace resolvent)

theorem expandWellFormed (n : Nat) (hn : 0 < n) (c : Clause) :
    WellFormed n (some (expand n c)) := by
  intro edges eq e he
  cases eq
  obtain ⟨⟨v, b⟩, _, mem⟩ := List.mem_flatMap.mp he
  have fromLiteral : e ∈ expandLiteral n (v, b) := mem
  by_cases hn : 0 < n
  · cases b with
    | true =>
        by_cases row : v / n ≤ n
        · have eq : e = (v / n, v % n) := by simpa [expandLiteral, row] using fromLiteral
          exact eq.symm ▸ ⟨row, Nat.mod_lt _ hn⟩
        · simp [expandLiteral, row] at fromLiteral
    | false =>
        simp only [expandLiteral, Bool.false_eq_true, if_false] at fromLiteral
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp fromLiteral
        have bound : p ≤ n := List.mem_range.mp (List.mem_filter.mp hp).1 |> Nat.le_of_lt_succ
        exact ⟨bound, Nat.mod_lt _ hn⟩
  · omega

theorem fromPure {n : Nat} (hn : 0 < n) {base lines : CNF} (proof : PureTrace base lines) :
    Dag n (base.map fun c => some (expand n c)) (lines.map fun c => some (expand n c)) := by
  induction proof with
  | nil => exact .nil
  | @resolve prior p q v _ hp hq _ _ ih =>
      have mapped (c : Clause) (mem : c ∈ prior ++ base) :
          some (expand n c) ∈ (prior.map fun d => some (expand n d)) ++
            (base.map fun d => some (expand n d)) := by
        rw [← List.map_append]
        exact List.mem_map.mpr ⟨c, mem, rfl⟩
      refine .add ih (mapped p hp) (mapped q hq) ?_
      intro i place critical hpTrue hqTrue
      apply (SatResolutionCritical.expand_correct hn critical _).mpr
      exact SatResolutionCritical.resolutionSound
        ((SatResolutionCritical.expand_correct hn critical _).mp hpTrue)
        ((SatResolutionCritical.expand_correct hn critical _).mp hqTrue)

theorem pureRefutationRestricts {n m : Nat} (hn : 0 < n) (plan : Plan n m)
    {base lines : CNF} (proof : PureTrace base lines) (empty : [] ∈ lines ++ base) :
    Dag m (base.map fun c => plan.apply (some (expand n c)))
      (lines.map fun c => plan.apply (some (expand n c))) ∧
    some [] ∈ (lines.map fun c => plan.apply (some (expand n c))) ++
      (base.map fun c => plan.apply (some (expand n c))) := by
  have wellFormed : ∀ c ∈ (lines.map fun d => some (expand n d)) ++
      (base.map fun d => some (expand n d)), WellFormed n c := by
    intro c hc
    rw [← List.map_append] at hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    exact expandWellFormed n hn d
  have emptyExpanded : some [] ∈ (lines.map fun d => some (expand n d)) ++
      (base.map fun d => some (expand n d)) := by
    rw [← List.map_append]
    exact List.mem_map.mpr ⟨[], empty, rfl⟩
  simpa [List.map_map, Function.comp_def] using
    restrictRefutation plan (fromPure hn proof) wellFormed emptyExpanded

open SatResolutionCritical (Bad badRows mem_badRows emptyBad initialBadCount)

def Rejects (n : Nat) (c : Option PositiveClause) (i : Nat) : Prop :=
  ∃ place, Critical n i place ∧ ¬ RestrictedHits n place c

def BaseGood (n : Nat) (base : Lines) : Prop :=
  ∀ c ∈ base, ∀ i j, Rejects n c i → Rejects n c j → i = j

private theorem reject_some {n i : Nat} {c : PositiveClause} :
    Rejects n (some c) i ↔ Bad n c i := Iff.rfl

theorem restrictBase {n row column : Nat} (rBound : row ≤ n + 1) (hBound : column < n + 1)
    {base : Lines} (baseGood : BaseGood (n + 1) base)
    (wf : ∀ c ∈ base, WellFormed (n + 1) c) :
    BaseGood n (base.map (reduce row column)) := by
  intro c hc i j fi fj
  obtain ⟨old, member, rfl⟩ := List.mem_map.mp hc
  have convert (k : Nat) (bad : Rejects n (reduce row column old) k) :
      Rejects (n + 1) old (insertIndex row k) := by
    obtain ⟨place, critical, falseSmall⟩ := bad
    refine ⟨_, liftCritical rBound hBound critical, ?_⟩
    exact fun h => falseSmall ((reduceTruth rBound hBound critical (wf old member)).mpr h)
  have eq := baseGood old member _ _ (convert i fi) (convert j fj)
  simpa [delete_insert] using congrArg (deleteIndex row) eq

private noncomputable def badList (n : Nat) (c : Option PositiveClause) : List Nat :=
  match c with
  | none => []
  | some edges => badRows n edges

private theorem mem_badList {n i : Nat} {c : Option PositiveClause} :
    i ∈ badList n c ↔ Rejects n c i := by
  cases c with
  | none => simp [badList, Rejects, RestrictedHits]
  | some edges =>
      rw [reject_some]
      constructor
      · exact fun h => (mem_badRows.mp h).2
      · intro h
        obtain ⟨place, critical, falseHit⟩ := h
        exact mem_badRows.mpr ⟨critical.omittedInRange, ⟨place, critical, falseHit⟩⟩

private theorem badListNodup (n : Nat) (c : Option PositiveClause) : (badList n c).Nodup := by
  cases c with
  | none => simp [badList]
  | some edges => exact List.filter_sublist.nodup List.nodup_range

private theorem badListInference {n : Nat} {parents : Lines} {c : Option PositiveClause}
    (step : Inference n parents c) :
    (badList n c).length ≤ (parents.flatMap (badList n)).length := by
  classical
  have subset : badList n c ⊆ parents.flatMap (badList n) := by
    intro i hi
    obtain ⟨place, critical, noC⟩ := mem_badList.mp hi
    have notAll : ¬ ∀ p ∈ parents, RestrictedHits n place p :=
      fun all => noC (step _ _ critical all)
    simp only [Classical.not_forall] at notAll
    obtain ⟨p, hp, noP⟩ := notAll
    exact List.mem_flatMap.mpr ⟨p, hp, mem_badList.mpr ⟨place, critical, noP⟩⟩
  exact (badListNodup n c).length_le_of_subset subset

private theorem parentCount {n k : Nat} (parents : Lines)
    (small : ∀ p ∈ parents, (badList n p).length ≤ k) :
    (parents.flatMap (badList n)).length ≤ parents.length * k := by
  induction parents with
  | nil => simp
  | cons p ps ih =>
      have head := small p List.mem_cons_self
      have tail := ih (fun p hp => small p (List.mem_cons_of_mem _ hp))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem baseSmall {n : Nat} {base : Lines} (good : BaseGood n base)
    {c : Option PositiveClause} (mem : c ∈ base) : (badList n c).length ≤ 1 := by
  cases eq : badList n c with
  | nil => simp
  | cons i rest =>
      have hi : i ∈ badList n c := by rw [eq]; exact List.mem_cons_self
      have restEmpty : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        have jBad : j ∈ badList n c := by
          rw [eq]
          exact List.mem_cons_of_mem _ hj
        have same := good c mem i j (mem_badList.mp hi) (mem_badList.mp jBad)
        have unique := badListNodup n c
        rw [eq, List.nodup_cons] at unique
        exact unique.1 (same.symm ▸ hj)
      simp [restEmpty]

private theorem dagBottleneck {a n k : Nat} {base lines : Lines} (good : BaseGood n base)
    (hk : 1 ≤ k) (proof : DagWith a n base lines)
    (crosses : ∃ c ∈ lines ++ base, k < (badList n c).length) :
    ∃ c ∈ lines, k < (badList n c).length ∧ (badList n c).length ≤ a * k := by
  classical
  induction proof with
  | nil =>
      obtain ⟨c, hc, big⟩ := crosses
      have small := baseSmall good hc
      omega
  | @addMany prior parents c _ available arity step ih =>
      by_cases earlier : ∃ c ∈ prior ++ base, k < (badList n c).length
      · obtain ⟨e, he, lower, upper⟩ := ih earlier
        exact ⟨e, List.mem_cons_of_mem _ he, lower, upper⟩
      · obtain ⟨e, he, lower⟩ := crosses
        rcases List.mem_cons.mp he with rfl | old
        · have smallParents : ∀ p ∈ parents, (badList n p).length ≤ k := by
            intro p hp
            exact Nat.le_of_not_gt (fun big => earlier ⟨p, available hp, big⟩)
          have limit := Nat.le_trans (parentCount parents smallParents)
            (Nat.mul_le_mul_right k arity)
          exact ⟨_, List.mem_cons_self, lower, Nat.le_trans (badListInference step) limit⟩
        · exact False.elim (earlier ⟨e, old, lower⟩)

theorem dagWideLine {a n k : Nat} {base lines : Lines} (good : BaseGood n base)
    (hk : 1 ≤ k) (small : k < n + 1) (proof : DagWith a n base lines)
    (empty : some [] ∈ lines ++ base) :
    ∃ c : PositiveClause, some c ∈ lines ∧
      (k + 1) * (n + 1 - a * k) ≤ c.eraseDups.length := by
  have total : (badList n (some [])).length = n + 1 := by
    have all := List.nodup_range (n := n + 1)
    have covers : List.range (n + 1) ⊆ badList n (some []) := by
      intro i hi
      exact mem_badList.mpr (reject_some.mpr (emptyBad (Nat.le_of_lt_succ (List.mem_range.mp hi))))
    have lower := all.length_le_of_subset covers
    have upper : (badList n (some [])).length ≤ (SatResolutionPigeonhole.pigeons n).length := by
      unfold badList badRows
      exact List.length_filter_le _ _
    simp [SatResolutionPigeonhole.pigeons] at lower upper
    omega
  obtain ⟨c, hc, low, high⟩ := dagBottleneck good hk proof ⟨some [], empty, by omega⟩
  cases c with
  | none => simp [badList] at low
  | some edges =>
      change k < (badRows n edges).length at low
      change (badRows n edges).length ≤ a * k at high
      have width := SatResolutionCritical.widthFromBadRows n edges
      exact ⟨edges, hc, Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) width⟩

theorem initialBaseGood {n : Nat} (hn : 0 < n) :
    BaseGood n ((SatResolutionPigeonhole.formula n).map fun c => some (expand n c)) := by
  intro c hc i j hi hj
  obtain ⟨old, member, rfl⟩ := List.mem_map.mp hc
  have count := initialBadCount hn member
  by_cases eq : i = j
  · exact eq
  · exfalso
    have two : ([i, j] : List Nat).Nodup := by simp [eq]
    have sub : ([i, j] : List Nat) ⊆ badList n (some (expand n old)) := by
      intro k hk
      rcases (show k = i ∨ k = j by simpa using hk) with rfl | rfl
      · exact mem_badList.mpr hi
      · exact mem_badList.mpr hj
    have fail := two.length_le_of_subset sub
    change 2 ≤ (badRows n (expand n old)).length at fail
    omega

open SatResolutionCritical (supportedWidth)

def grid (n : Nat) : List Edge :=
  (List.range (n + 1)).flatMap fun p => (List.range n).map (p, ·)

theorem mem_grid {n : Nat} {e : Edge} : e ∈ grid n ↔ e.1 ≤ n ∧ e.2 < n := by
  rcases e with ⟨p, h⟩
  constructor
  · intro mem
    obtain ⟨q, hq, inner⟩ := List.mem_flatMap.mp mem
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp inner
    cases eq
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hq), List.mem_range.mp hk⟩
  · intro ⟨hp, hh⟩
    exact List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp),
      List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩⟩

theorem gridLength (n : Nat) : (grid n).length = (n + 1) * n := by
  have count (rows : List Nat) :
      (rows.flatMap fun p => (List.range n).map (p, ·)).length = rows.length * n := by
    induction rows with
    | nil => simp
    | cons p ps ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simpa [grid] using count (List.range (n + 1))

private theorem nodupMap {α β : Type} {xs : List α} {f : α → β} (unique : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp unique).imp_of_mem
    (fun hx hy ne eq => ne (inj _ hx _ hy eq))

theorem gridNodup (n : Nat) : (grid n).Nodup := by
  have rowsNodup (rows : List Nat) (unique : rows.Nodup) :
      (rows.flatMap fun p => (List.range n).map (p, ·)).Nodup := by
    induction rows with
    | nil => simp
    | cons p tail ih =>
        obtain ⟨fresh, tailNoDup⟩ := List.nodup_cons.mp unique
        simp only [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨nodupMap List.nodup_range (fun _ _ _ _ eq =>
          congrArg Prod.snd eq), ih tailNoDup, ?_⟩
        intro x hx y hy eq
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, inner⟩ := List.mem_flatMap.mp hy
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp inner
        have same : p = q := congrArg Prod.fst eq
        exact fresh (same.symm ▸ hq)
  exact rowsNodup _ List.nodup_range

theorem dagGridWideLine {a n k : Nat} {base lines : Lines} (good : BaseGood n base)
    (hk : 1 ≤ k) (small : k < n + 1) (proof : DagWith a n base lines)
    (wf : ∀ c ∈ lines, WellFormed n c) (empty : some [] ∈ lines ++ base) :
    ∃ c : PositiveClause, some c ∈ lines ∧
      (k + 1) * (n + 1 - a * k) ≤ supportedWidth (grid n) c := by
  have crosses : k < (badList n (some [])).length := by
    have covers : List.range (n + 1) ⊆ badList n (some []) := by
      intro i hi
      exact mem_badList.mpr (reject_some.mpr (emptyBad (Nat.le_of_lt_succ (List.mem_range.mp hi))))
    have lower := List.nodup_range.length_le_of_subset covers
    simp at lower
    omega
  obtain ⟨c, hc, low, high⟩ := dagBottleneck good hk proof ⟨some [], empty, crosses⟩
  cases c with
  | none => simp [badList] at low
  | some edges =>
      change k < (badRows n edges).length at low
      change (badRows n edges).length ≤ a * k at high
      have unique : (badRows n edges).Nodup := List.filter_sublist.nodup List.nodup_range
      obtain ⟨witness, noDup, covered, len, _⟩ :=
        SatResolutionCritical.allEdges (badRows n edges) (fun _ h => h) unique
      have maps : witness ⊆ (grid n).filter (fun e => decide (e ∈ edges)) := by
        intro e he
        exact List.mem_filter.mpr ⟨mem_grid.mpr (wf (some edges) hc edges rfl e (covered he)),
          decide_eq_true (covered he)⟩
      have size := noDup.length_le_of_subset maps
      have complement : (SatResolutionCritical.goodRows n edges).length =
          n + 1 - (badRows n edges).length := by
        have count := SatResolutionCritical.rows_partition n edges
        omega
      rw [len, complement] at size
      exact ⟨edges, hc, Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) size⟩

private theorem reduceWidth {n row column : Nat} {c d : PositiveClause}
    (eq : reduce row column (some c) = some d) :
    supportedWidth (grid n) d ≤ supportedWidth (grid (n + 1)) c := by
  by_cases solved : (row, column) ∈ c
  · simp [reduce, restrictEdges, solved] at eq
  · simp only [reduce, restrictEdges, if_neg solved, Option.map_some, Option.some.injEq] at eq
    subst d
    let remaining := c.filter fun e => decide (e.1 ≠ row ∧ e.2 ≠ column)
    let small := (grid n).filter fun e => decide (e ∈ remaining.map (reduceEdge row column))
    let restored := fun (e : Edge) => (insertIndex row e.1, insertIndex column e.2)
    have unique : small.Nodup := List.filter_sublist.nodup (gridNodup n)
    have restoredUnique : (small.map restored).Nodup :=
      nodupMap unique (fun a _ b _ equal => by
        have p := congrArg (fun e : Edge => deleteIndex row e.1) equal
        have h := congrArg (fun e : Edge => deleteIndex column e.2) equal
        apply Prod.ext
        · simpa [restored, delete_insert] using p
        · simpa [restored, delete_insert] using h)
    have supported : small.map restored ⊆ (grid (n + 1)).filter (fun e => decide (e ∈ c)) := by
      intro e he
      obtain ⟨edge, member, rfl⟩ := List.mem_map.mp he
      obtain ⟨available, fromOld⟩ := List.mem_filter.mp member
      obtain ⟨pBound, hBound⟩ := mem_grid.mp available
      obtain ⟨⟨p, h⟩, survives, rfl⟩ := List.mem_map.mp (of_decide_eq_true fromOld)
      obtain ⟨old, away⟩ := List.mem_filter.mp survives
      have ⟨pNe, hNe⟩ : p ≠ row ∧ h ≠ column := by simpa using away
      exact List.mem_filter.mpr ⟨mem_grid.mpr
        ⟨Nat.le_of_lt_succ (insert_lt (Nat.lt_succ_of_le pBound)), insert_lt hBound⟩,
        by simpa [restored, reduceEdge, insert_delete pNe, insert_delete hNe] using decide_eq_true old⟩
    have bound := restoredUnique.length_le_of_subset supported
    simpa only [List.length_map, small, remaining, supportedWidth] using bound

def wideLines (n threshold : Nat) (lines : Lines) : List PositiveClause :=
  lines.filterMap fun c => c.bind fun edges =>
    if threshold ≤ supportedWidth (grid n) edges then some edges else none

private theorem wideLines_length (n threshold : Nat) (lines : Lines) :
    (wideLines n threshold lines).length ≤ lines.length := by
  exact List.length_filterMap_le _ _

private theorem wideMem {n w : Nat} {lines : Lines} {c : PositiveClause}
    (mem : c ∈ wideLines n w lines) : w ≤ supportedWidth (grid n) c := by
  obtain ⟨source, _, eq⟩ := List.mem_filterMap.mp mem
  cases source with
  | none => simp at eq
  | some old =>
      by_cases enough : w ≤ supportedWidth (grid n) old
      · simp [enough] at eq
        simpa [← eq] using enough
      · simp [enough] at eq

private theorem countAfterRestriction (n w row column : Nat) (lines : Lines) :
    (wideLines n w (lines.map (reduce row column))).length ≤
    ((wideLines (n + 1) w lines).filterMap (restrictEdges row column)).length := by
  induction lines with
  | nil => simp [wideLines]
  | cons head tail ih =>
      cases head with
      | none => simpa [wideLines, reduce] using ih
      | some c =>
          by_cases satisfied : (row, column) ∈ c
          · by_cases enough : w ≤ supportedWidth (grid (n + 1)) c <;>
              simpa [wideLines, reduce, restrictEdges, satisfied, enough] using ih
          · let rest := c.filter fun e => decide (e.1 ≠ row ∧ e.2 ≠ column)
            let moved := rest.map (reduceEdge row column)
            have same : reduce row column (some c) = some moved := by
              simp [reduce, restrictEdges, satisfied, moved, rest]
            simp only [List.map_cons, same]
            by_cases still : w ≤ supportedWidth (grid n) moved
            · have enough := Nat.le_trans still (reduceWidth same)
              simpa [wideLines, List.filterMap_cons, restrictEdges, satisfied, still, enough] using
                Nat.succ_le_succ ih
            · by_cases enough : w ≤ supportedWidth (grid (n + 1)) c
              · simpa [wideLines, List.filterMap_cons, restrictEdges, satisfied, still, enough] using
                  Nat.le_trans ih (Nat.le_succ _)
              · simpa [wideLines, List.filterMap_cons, restrictEdges, satisfied, still, enough] using ih

structure Refutation (n : Nat) (arity : Nat := 3) where
  base : Lines
  lines : Lines
  dag : DagWith arity n base lines
  wf : ∀ c ∈ lines ++ base, WellFormed n c
  good : BaseGood n base
  empty : some [] ∈ lines ++ base

def Refutation.count {arity n : Nat} (proof : Refutation n arity) (w : Nat) : Nat :=
  (wideLines n w proof.lines).length

def Refutation.restrict {arity n : Nat} (proof : Refutation (n + 1) arity)
    (row column : Nat) (rBound : row ≤ n + 1) (hBound : column < n + 1) : Refutation n arity where
  base := proof.base.map (reduce row column)
  lines := proof.lines.map (reduce row column)
  dag := (restrictDag rBound hBound proof.dag proof.wf).1
  wf := (restrictDag rBound hBound proof.dag proof.wf).2
  good := restrictBase rBound hBound proof.good
    (fun c h => proof.wf c (List.mem_append.mpr (.inr h)))
  empty := by
    rw [← List.map_append]
    exact List.mem_map.mpr ⟨some [], proof.empty, by simp [reduce, restrictEdges]⟩

/-- A block of this many greedy restrictions halves the wide-line count.
    The bound depends only on the maximum number of parents per inference. -/
def discardBlock (arity : Nat) : Nat := (2 * (arity + 1) + 1) * (2 * (arity + 1))

theorem discardBlockPositive (arity : Nat) : 0 < discardBlock arity :=
  Nat.mul_pos (by omega) (by omega)

private theorem countPositive {arity t n : Nat} (pos : 0 < t) (large : (arity + 1) * t ≤ n)
    (proof : Refutation n arity) : 1 ≤ proof.count (t * t) := by
  obtain ⟨c, hc, width⟩ := dagGridWideLine proof.good (k := t) (by omega) (by
    have lower := Nat.mul_le_mul_right t (show 1 ≤ arity + 1 by omega)
    simp only [Nat.one_mul] at lower; omega)
    proof.dag (fun d hd => proof.wf d (List.mem_append.mpr (.inl hd))) proof.empty
  have wide : t * t ≤ supportedWidth (grid n) c :=
    have step : (arity + 1) * t = arity * t + t := by rw [Nat.add_mul, Nat.one_mul]
    Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) width
  have mem : c ∈ wideLines n (t * t) proof.lines :=
    List.mem_filterMap.mpr ⟨some c, hc, by simp [wide]⟩
  have len := List.length_pos_of_mem mem
  exact len

private theorem greedyStep {arity n t : Nat} (pos : 0 < t) (small : n + 1 ≤ 2 * (arity + 1) * t)
    (proof : Refutation (n + 1) arity) :
    ∃ next : Refutation n arity,
      next.count (t * t) + (discardBlock arity) * next.count (t * t) ≤ (discardBlock arity) * proof.count (t * t) := by
  let tracked := wideLines (n + 1) (t * t) proof.lines
  have nonempty : grid (n + 1) ≠ [] := by
    have positive : 0 < (grid (n + 1)).length := by
      rw [gridLength]
      exact Nat.mul_pos (by omega) (by omega)
    intro eq
    simp [eq] at positive
  obtain ⟨⟨row, col⟩, he, killed⟩ := SatResolutionCritical.greedyRestriction
    (grid (n + 1)) tracked (t * t) nonempty (fun _ h => wideMem h)
  have ⟨rBound, hBound⟩ := mem_grid.mp he
  let next := proof.restrict row col rBound hBound
  have survivors : next.count (t * t) ≤ (tracked.filterMap (restrictEdges row col)).length :=
    countAfterRestriction n (t * t) row col proof.lines
  have gridCap : (grid (n + 1)).length ≤ (discardBlock arity) * (t * t) := by
    rw [gridLength]
    calc
      _ ≤ ((2 * (arity + 1) + 1) * t) * (2 * (arity + 1) * t) := by
        rw [Nat.add_mul (2 * (arity + 1)) 1 t, Nat.one_mul]
        exact Nat.mul_le_mul (show n + 1 + 1 ≤ 2 * (arity + 1) * t + t by omega) small
      _ = _ := by simp [discardBlock, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have capacity := Nat.mul_le_mul gridCap
    (show tracked.length - (tracked.filterMap (restrictEdges row col)).length ≤
      tracked.length - next.count (t * t) by omega)
  have product := Nat.le_trans killed capacity
  have rearranged : ((discardBlock arity) * (t * t)) * (tracked.length - next.count (t * t)) =
      (t * t) * ((discardBlock arity) * (tracked.length - next.count (t * t))) := by
    simp [Nat.mul_assoc, Nat.mul_comm]
  rw [rearranged] at product
  have reduction := Nat.le_of_mul_le_mul_left product (Nat.mul_pos pos pos)
  have bound : next.count (t * t) + (discardBlock arity) * next.count (t * t) ≤ (discardBlock arity) * tracked.length := by
    have within : (tracked.filterMap (restrictEdges row col)).length ≤ tracked.length :=
      List.length_filterMap_le _ _
    have countLe : next.count (t * t) ≤ tracked.length := Nat.le_trans survivors within
    have prodLe := Nat.mul_le_mul_left (discardBlock arity) countLe
    have remainingLe : next.count (t * t) ≤ discardBlock arity *
        (tracked.length - next.count (t * t)) := Nat.le_trans countLe reduction
    rw [Nat.mul_sub_left_distrib] at remainingLe
    omega
  exact ⟨next, bound⟩

/-- After k greedy restrictions, the accumulated decrease is at least k/D
    times the number of wide clauses still present. -/
private theorem runGreedy {arity n k t : Nat} (pos : 0 < t) (small : n + k ≤ 2 * (arity + 1) * t)
    (proof : Refutation (n + k) arity) :
    ∃ next : Refutation n arity,
      k * next.count (t * t) + (discardBlock arity) * next.count (t * t) ≤ (discardBlock arity) * proof.count (t * t) := by
  induction k with
  | zero => exact ⟨proof, by simp⟩
  | succ k ih =>
      obtain ⟨one, step⟩ := greedyStep pos small proof
      obtain ⟨last, accumulated⟩ := ih (by omega) one
      have remaining : last.count (t * t) ≤ one.count (t * t) :=
        Nat.le_of_mul_le_mul_left (by omega : (discardBlock arity) * last.count (t * t) ≤ (discardBlock arity) * one.count (t * t))
          (discardBlockPositive arity)
      refine ⟨last, ?_⟩
      rw [Nat.succ_mul]
      omega

private theorem exponentialCount {arity t m : Nat} (pos : 0 < t) (small : (arity + 1) * t + (discardBlock arity) * m ≤ 2 * (arity + 1) * t)
    (proof : Refutation ((arity + 1) * t + (discardBlock arity) * m) arity) : 2 ^ m ≤ proof.count (t * t) := by
  induction m with
  | zero => exact countPositive pos (by omega) proof
  | succ m ih =>
      have eq : (arity + 1) * t + (discardBlock arity) * (m + 1) = ((arity + 1) * t + (discardBlock arity) * m) + (discardBlock arity) := by rw [Nat.mul_succ, Nat.add_assoc]
      generalize movedEq : (eq ▸ proof : Refutation (((arity + 1) * t + (discardBlock arity) * m) + (discardBlock arity)) arity) = moved
      have same : moved.count (t * t) = proof.count (t * t) := by
        subst moved
        have countCast {a b : Nat} (h : a = b) (p : Refutation a arity) :
            (h ▸ p : Refutation b arity).count (t * t) = p.count (t * t) := by cases h; rfl
        exact countCast eq proof
      rw [eq] at small
      obtain ⟨smaller, bound⟩ := runGreedy (k := discardBlock arity) pos small moved
      have smallCount := ih (by omega) smaller
      have doubled : 2 * smaller.count (t * t) ≤ moved.count (t * t) := by
        apply Nat.le_of_mul_le_mul_left (c := discardBlock arity) _ (discardBlockPositive arity)
        rw [← Nat.mul_assoc, Nat.mul_two, Nat.add_mul]
        exact bound
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m), ← same]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 smallCount) doubled

def fromPigeonhole {n : Nat} (hn : 0 < n) {lines : CNF}
    (proof : PureTrace (SatResolutionPigeonhole.formula n) lines)
    (empty : [] ∈ lines ++ SatResolutionPigeonhole.formula n) : Refutation n where
  base := (SatResolutionPigeonhole.formula n).map fun c => some (expand n c)
  lines := lines.map fun c => some (expand n c)
  dag := fromPure hn proof
  wf := by
    intro c hc
    rw [← List.map_append] at hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    exact expandWellFormed n hn d
  good := initialBaseGood hn
  empty := by
    rw [← List.map_append]
    exact List.mem_map.mpr ⟨[], empty, rfl⟩

private theorem reduceTo {arity n extra : Nat} (proof : Refutation (n + extra) arity) :
    ∃ smaller : Refutation n arity, smaller.lines.length = proof.lines.length := by
  induction extra with
  | zero => exact ⟨proof, rfl⟩
  | succ extra ih =>
      let one := proof.restrict 0 0 (by omega) (by omega)
      obtain ⟨smaller, same⟩ := ih one
      exact ⟨smaller, same.trans (List.length_map ..)⟩

/-- Exponential lower bound for any fixed bound on the number of parents.
    Inputs are not charged. -/
theorem refutationExponentialWith {arity n m : Nat} (pos : 0 < m)
    (enough : 2 * discardBlock arity * m ≤ n) (original : Refutation n arity) :
    2 ^ m ≤ original.lines.length := by
  let t := (4 * (arity + 1) + 2) * m
  have blockEq : discardBlock arity = (arity + 1) * (4 * (arity + 1) + 2) := by
    unfold discardBlock
    calc
      _ = (arity + 1) * (2 * (2 * (arity + 1) + 1)) := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc]
  have first : (arity + 1) * t = discardBlock arity * m := by
    dsimp [t]
    rw [blockEq, Nat.mul_assoc]
  have twice : 2 * discardBlock arity * m = (arity + 1) * t + discardBlock arity * m := by
    rw [first, Nat.mul_assoc, Nat.two_mul]
  have small : (arity + 1) * t + discardBlock arity * m ≤ 2 * (arity + 1) * t := by
    rw [← twice, Nat.mul_assoc _ _ t, first, Nat.mul_assoc]
    exact Nat.le_refl _
  have start := Nat.le_trans (Nat.le_refl _) enough
  rw [twice] at start
  have eq : n = ((arity + 1) * t + discardBlock arity * m) +
      (n - ((arity + 1) * t + discardBlock arity * m)) := by omega
  generalize movedEq : (eq ▸ original : Refutation _ arity) = moved
  have same : moved.lines.length = original.lines.length := by
    subst moved
    have transportLength {a b : Nat} (h : a = b) (r : Refutation a arity) :
        (h ▸ r : Refutation b arity).lines.length = r.lines.length := by cases h; rfl
    exact transportLength eq original
  obtain ⟨trimmed, sameTrimmed⟩ := reduceTo moved
  have positive : 0 < t := Nat.mul_pos (by omega) pos
  have large := exponentialCount (t := t) (m := m) positive small trimmed
  exact (sameTrimmed.trans same) ▸ Nat.le_trans large (wideLines_length _ _ _)

theorem refutationExponential {n m : Nat} (pos : 0 < m) (enough : 144 * m ≤ n)
    (original : Refutation n) : 2 ^ m ≤ original.lines.length :=
  refutationExponentialWith pos enough original

/-- The bound specializes to pure resolution on the original unary CNF. -/
theorem pigeonholeExponentialOfLe {n m : Nat} (pos : 0 < m) (enough : 144 * m ≤ n)
    {lines : CNF} (proof : PureTrace (SatResolutionPigeonhole.formula n) lines)
    (empty : [] ∈ lines ++ SatResolutionPigeonhole.formula n) :
    2 ^ m ≤ lines.length := by
  simpa [fromPigeonhole] using refutationExponential pos enough
    (fromPigeonhole (n := n) (by omega) proof empty)

theorem pigeonholeExponential {m : Nat} (pos : 0 < m) {lines : CNF}
    (proof : PureTrace (SatResolutionPigeonhole.formula (144 * m)) lines)
    (empty : [] ∈ lines ++ SatResolutionPigeonhole.formula (144 * m)) :
    2 ^ m ≤ lines.length :=
  pigeonholeExponentialOfLe pos (Nat.le_refl _) proof empty

theorem pigeonholeReplayExponential {m : Nat} (pos : 0 < m)
    {ordinary parts lines : CNF} {footprint : Clause}
    (run : SatResolutionSlice.BoundedReplay (SatResolutionPigeonhole.formula (144 * m))
      ordinary parts footprint lines)
    (empty : [] ∈ lines ++ SatResolutionPigeonhole.formula (144 * m)) :
    2 ^ m ≤ SatResolutionPigeonhole.Budget ordinary parts footprint :=
  SatResolutionSlice.lowerBoundTransfers run empty (fun _ proof => pigeonholeExponential pos proof)

private theorem pairsQuadratic (rows : List Nat) :
    (SatResolutionPigeonhole.pairs rows).length ≤ rows.length * rows.length := by
  induction rows with
  | nil => simp [SatResolutionPigeonhole.pairs]
  | cons p tail ih =>
      simp only [SatResolutionPigeonhole.pairs, List.length_append, List.length_map, List.length_cons]
      rw [Nat.add_mul, Nat.mul_add tail.length, Nat.one_mul]
      omega

private theorem sizeCubic (n : Nat) :
    SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula n) + 1 ≤
      5 * (n + 1) ^ 3 := by
  rw [SatResolutionPigeonhole.inputSize]
  let u := n + 1
  have cap : (SatResolutionPigeonhole.pairs (SatResolutionPigeonhole.pigeons n)).length ≤ u * u := by
    simpa [SatResolutionPigeonhole.pigeons, u] using pairsQuadratic (SatResolutionPigeonhole.pigeons n)
  have product := Nat.mul_le_mul cap (show n ≤ u by omega)
  have square : u * u ≤ u ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    simpa using Nat.mul_le_mul_left (u * u) (show 1 ≤ u by omega)
  have cubic : u * u * u = u ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]
  rw [cubic] at product
  have one : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u (by omega)
  change u * u + 3 * ((SatResolutionPigeonhole.pairs
    (SatResolutionPigeonhole.pigeons n)).length * n) + 1 ≤ 5 * u ^ 3
  omega

private theorem lePowerTwo (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ]
      have positive : 0 < 2 ^ n := Nat.pow_pos (by decide)
      omega

private theorem squareLePowerTwo (n : Nat) (large : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases lower : 4 ≤ n
      · have size := ih lower
        have linear : 3 * n ≤ n * n :=
          Nat.mul_le_mul_right n (by omega)
        rw [Nat.pow_succ, Nat.add_mul, Nat.mul_add n, Nat.one_mul, Nat.mul_one]
        omega
      · have eq : n = 3 := by omega
        subst n
        decide

private theorem polynomialVsExponential (c d : Nat) :
    ∃ m : Nat, 0 < m ∧
      c * (SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula (144 * m)) + 1) ^ d
        < 2 ^ m := by
  let j := c + 30 * d + 10
  let m := 2 ^ j
  have positive : 0 < m := Nat.pow_pos (by decide)
  have rowBound : 144 * m + 1 ≤ 2 ^ (j + 8) := by
    rw [Nat.pow_add]
    change 144 * m + 1 ≤ m * 256
    rw [Nat.mul_comm m 256]
    omega
  have sizeBound :
      SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula (144 * m)) + 1 ≤
        2 ^ (3 * j + 27) := by
    calc
      _ ≤ 5 * (144 * m + 1) ^ 3 := sizeCubic _
      _ ≤ 8 * (2 ^ (j + 8)) ^ 3 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left rowBound 3)
      _ = 2 ^ (3 * j + 27) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        omega
  have exponent : c + (3 * j + 27) * d < m := by
    have jLarge : 4 ≤ j := by dsimp [j]; omega
    have jPos : 0 < j := by omega
    have linear : c + (3 * j + 27) * d ≤ (3 * d + 2) * j := by
      rw [Nat.add_mul, Nat.add_mul]
      have equal : 3 * j * d = 3 * d * j := by simp [Nat.mul_assoc, Nat.mul_comm]
      rw [equal]
      dsimp [j]
      omega
    have strict : (3 * d + 2) * j < j * j :=
      Nat.mul_lt_mul_of_pos_right (by dsimp [j]; omega) jPos
    exact Nat.lt_of_le_of_lt linear (Nat.lt_of_lt_of_le strict (squareLePowerTwo j jLarge))
  refine ⟨m, positive, ?_⟩
  calc
    _ ≤ 2 ^ c * (2 ^ (3 * j + 27)) ^ d :=
      Nat.mul_le_mul (lePowerTwo c) (Nat.pow_le_pow_left sizeBound d)
    _ = 2 ^ (c + (3 * j + 27) * d) := by
      rw [Nat.pow_add 2 c ((3 * j + 27) * d), Nat.pow_mul 2 (3 * j + 27) d]
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) exponent

/-- The external premise in the replay transfer is now a proved theorem. -/
theorem pigeonholeSuperpolynomialResolution : SatResolutionPigeonhole.SuperpolynomialResolution := by
  intro c d
  obtain ⟨m, positive, bound⟩ := polynomialVsExponential c d
  refine ⟨144 * m, 2 ^ m, bound, ?_⟩
  intro lines proof empty
  have exp := pigeonholeExponential positive proof empty
  omega

theorem pigeonholeSuperpolynomialReplay (c d : Nat) :
    ∃ n : Nat, ∀ {ordinary parts lines : CNF} {footprint : Clause},
      SatResolutionSlice.BoundedReplay (SatResolutionPigeonhole.formula n)
        ordinary parts footprint lines → [] ∈ lines ++ SatResolutionPigeonhole.formula n →
      c * (SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula n) + 1) ^ d <
        SatResolutionPigeonhole.Budget ordinary parts footprint :=
  SatResolutionPigeonhole.superpolynomialReplay pigeonholeSuperpolynomialResolution c d

#print axioms pureRefutationRestricts
#print axioms restrictBase
#print axioms dagWideLine
#print axioms dagGridWideLine
#print axioms refutationExponentialWith
#print axioms refutationExponential
#print axioms pigeonholeExponentialOfLe
#print axioms pigeonholeReplayExponential
#print axioms pigeonholeSuperpolynomialResolution
#print axioms pigeonholeSuperpolynomialReplay

end SatResolutionRestriction
