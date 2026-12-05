import SatNeuralCache

/-! A connected 3-CNF family with index-specific signed occurrence
signatures. Every partial selector assignment remains recoverable even
after a sign-preserving variable renaming. -/

namespace SatRenamingCache

open SatNeuralCache (State root setBit complete)

inductive Vertex (n : Nat)
  | selector (i : Fin n)
  | anchor (i : Fin n)
  | marker (i : Fin n)
  | tag (i : Fin n) (j : Nat)
  | hub
  | conflictA
  | conflictB
  deriving DecidableEq

abbrev Lit (n : Nat) := Vertex n × Bool
abbrev Clause (n : Nat) := List (Lit n)
abbrev Formula (n : Nat) := List (Clause n)

def pos {n : Nat} (v : Vertex n) : Lit n := (v, true)
def neg {n : Nat} (v : Vertex n) : Lit n := (v, false)

def tagCount {n : Nat} (i : Fin n) : Nat := 4 + 2 * i.val

def tags {n : Nat} (i : Fin n) : Formula n :=
  (List.range (tagCount i)).map fun j => [neg (.anchor i), pos (.tag i j)]

def stem {n : Nat} (i : Fin n) : Clause n := [pos .hub, pos (.anchor i)]

def markerClause {n : Nat} (i : Fin n) (b : Bool) : Clause n :=
  [(.anchor i, !b), pos (.marker i)]

def choice {n : Nat} (i : Fin n) (state : Option Bool) : Formula n :=
  match state with
  | none => [pos (.selector i) :: markerClause i false, neg (.selector i) :: markerClause i true]
  | some b => [markerClause i b]

def block {n : Nat} (i : Fin n) (state : Option Bool) : Formula n :=
  (stem i :: tags i) ++ choice i state

def bridge (n : Nat) : Clause n := [pos .hub, pos .conflictA]

def core (n : Nat) : Formula n :=
  [[pos .conflictA, pos .conflictB], [pos .conflictA, neg .conflictB],
    [neg .conflictA, pos .conflictB], [neg .conflictA, neg .conflictB]]

def residual {n : Nat} (s : State n) : Formula n :=
  (List.finRange n).flatMap (fun i => block i (s i)) ++ (bridge n :: core n)

def assigned {n : Nat} (s : State n) : Vertex n → Option Bool
  | .selector i => s i
  | _ => none

def restrictClause {n : Nat} (s : State n) (c : Clause n) : Option (Clause n) :=
  if c.any (fun l => assigned s l.1 == some l.2) then none
  else some (c.filter fun l => (assigned s l.1).isNone)

theorem actualResidual {n : Nat} (s : State n) :
    (residual (root n)).filterMap (restrictClause s) = residual s := by
  have fixed (i : Fin n) : (tags i).filterMap (restrictClause s) = tags i := by
    simp [tags, restrictClause, pos, neg, assigned, List.filterMap_map, Function.comp_def]
  have localEq (i : Fin n) : (block i none).filterMap (restrictClause s) = block i (s i) := by
    cases bit : s i with
    | none => simp [block, choice, fixed, stem, markerClause, restrictClause, assigned, pos, neg, bit]
    | some b => cases b <;>
        simp [block, choice, fixed, stem, markerClause, restrictClause, assigned, pos, neg, bit]
  simp [residual, root, List.filterMap_append, List.filterMap_flatMap, localEq,
    bridge, core, restrictClause, assigned, pos, neg]

def Adjacent {n : Nat} (f : Formula n) (a b : Vertex n) : Prop :=
  ∃ c ∈ f, (∃ sign, (a, sign) ∈ c) ∧ ∃ sign, (b, sign) ∈ c

def Occurs {n : Nat} (f : Formula n) (v : Vertex n) : Prop :=
  ∃ c ∈ f, ∃ sign, (v, sign) ∈ c

/-- Each occurring variable is within two incidence edges of the hub. -/
theorem connected {n : Nat} (s : State n) {v : Vertex n} (mem : Occurs (residual s) v) :
    v = .hub ∨ Adjacent (residual s) v .hub ∨
      ∃ u, Adjacent (residual s) v u ∧ Adjacent (residual s) u .hub := by
  obtain ⟨c, hc, sign, lit⟩ := mem
  rcases List.mem_append.mp hc with localClause | endClause
  · obtain ⟨i, hi, member⟩ := List.mem_flatMap.mp localClause
    have anchored : ∃ polarity, (.anchor i, polarity) ∈ c := by
      rcases List.mem_append.mp member with fixed | selected
      · rcases List.mem_cons.mp fixed with rfl | tagged
        · exact ⟨true, by simp [stem, pos]⟩
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp tagged
          exact ⟨false, by simp [neg]⟩
      · cases bit : s i with
        | none =>
            simp [bit, choice] at selected
            rcases selected with rfl | rfl
            · exact ⟨true, by simp [markerClause, pos]⟩
            · exact ⟨false, by simp [markerClause, pos]⟩
        | some b =>
            have eq : c = markerClause i b := by simpa [choice, bit] using selected
            exact ⟨!b, by simp [eq, markerClause]⟩
    have stemMem : stem i ∈ residual s :=
      List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i, hi, by simp [block]⟩))
    exact .inr (.inr ⟨.anchor i, ⟨c, hc, ⟨sign, lit⟩, anchored⟩,
      ⟨stem i, stemMem, ⟨true, by simp [stem, pos]⟩, ⟨true, by simp [stem, pos]⟩⟩⟩)
  · have bridgeMem : bridge n ∈ residual s :=
      List.mem_append.mpr (.inr List.mem_cons_self)
    rcases List.mem_cons.mp endClause with rfl | inCore
    · exact .inr (.inl ⟨bridge n, bridgeMem, ⟨sign, lit⟩, ⟨true, by simp [bridge, pos]⟩⟩)
    · have coreA : ∃ polarity, (.conflictA, polarity) ∈ c := by
        simp [core] at inCore
        rcases inCore with rfl | rfl | rfl | rfl
        · exact ⟨true, by simp [pos]⟩
        · exact ⟨true, by simp [pos]⟩
        · exact ⟨false, by simp [neg]⟩
        · exact ⟨false, by simp [neg]⟩
      exact .inr (.inr ⟨.conflictA, ⟨c, hc, ⟨sign, lit⟩, coreA⟩,
        ⟨bridge n, bridgeMem, ⟨true, by simp [bridge, pos]⟩, ⟨true, by simp [bridge, pos]⟩⟩⟩)

theorem residualWidth {n : Nat} (s : State n) {c : Clause n} (hc : c ∈ residual s) :
    c.length = 2 ∨ c.length = 3 := by
  rcases List.mem_append.mp hc with localClause | endClause
  · obtain ⟨i, _, member⟩ := List.mem_flatMap.mp localClause
    rcases List.mem_append.mp member with fixed | selected
    · rcases List.mem_cons.mp fixed with rfl | tagged
      · simp [stem]
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp tagged
        simp
    · cases bit : s i with
      | none =>
          simp [bit, choice] at selected
          rcases selected with rfl | rfl <;> simp [markerClause]
      | some b =>
          have eq : c = markerClause i b := by simpa [bit, choice] using selected
          simp [eq, markerClause]
  · simp [bridge, core] at endClause
    rcases endClause with rfl | rfl | rfl | rfl | rfl <;> simp

def Satisfies {n : Nat} (a : Vertex n → Bool) (f : Formula n) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

theorem unsatisfiable {n : Nat} (s : State n) (a : Vertex n → Bool) :
    ¬ Satisfies a (residual s) := by
  intro sat
  have conflict : [(Vertex.conflictA, !(a .conflictA)), (.conflictB, !(a .conflictB))] ∈ core n := by
    cases a .conflictA <;> cases a .conflictB <;> simp [core, pos, neg]
  obtain ⟨l, hl, trueLit⟩ := sat _
    (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ conflict)))
  rcases List.mem_cons.mp hl with rfl | other
  · cases h : a .conflictA <;> simp [h] at trueLit
  · have eq : l = (.conflictB, !(a .conflictB)) := by simpa using other
    subst l
    cases h : a .conflictB <;> simp [h] at trueLit

def degree {n : Nat} (f : Formula n) (l : Lit n) : Nat :=
  (f.map (List.count l)).sum

private theorem degreeCons {n : Nat} (l : Lit n) (c : Clause n) (f : Formula n) :
    degree (c :: f) l = c.count l + degree f l := rfl

private theorem degreeAppend {n : Nat} (l : Lit n) (f g : Formula n) :
    degree (f ++ g) l = degree f l + degree g l := by
  simp [degree, List.map_append, List.sum_append]

private theorem degreeFlatMap {n : Nat} {α : Type} (l : Lit n) (xs : List α)
    (f : α → Formula n) :
    degree (xs.flatMap f) l = (xs.map fun x => degree (f x) l).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, degreeAppend, ih, List.map_cons, List.sum_cons]

private theorem sumSingle {α : Type} [DecidableEq α] (xs : List α) (unique : xs.Nodup)
    (i : α) (weight : Nat) :
    (xs.map fun j => if j = i then weight else 0).sum = if i ∈ xs then weight else 0 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
      by_cases eq : j = i
      · subst j
        simp [ih tail, fresh]
      · simp [ih tail, eq, Ne.symm eq]

private theorem sumZeros {α : Type} (xs : List α) :
    (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using ih

private theorem tagNegDegree {n : Nat} (i : Fin n) (v : Vertex n) :
    degree (tags i) (neg v) = if v = .anchor i then tagCount i else 0 := by
  have each (rows : List Nat) :
      degree (rows.map fun j => [neg (.anchor i), pos (.tag i j)]) (neg v) =
        if v = .anchor i then rows.length else 0 := by
    induction rows with
    | nil => simp [degree]
    | cons j rows ih =>
        by_cases eq : v = .anchor i
        · subst v
          have prev : degree (rows.map fun k => [neg (.anchor i), pos (.tag i k)])
              (neg (.anchor i)) = rows.length := by simpa using ih
          have k : [neg (.anchor i), pos (.tag i j)].count (neg (.anchor i)) = 1 := by
            simp [neg, pos]
          rw [List.map_cons, degreeCons, k, prev]
          simp [Nat.add_comm]
        · simp only [List.map_cons, degreeCons, ih, if_neg eq, List.length_cons]
          have k : [neg (.anchor i), pos (.tag i j)].count (neg v) = 0 := by
            simp [neg, pos, Ne.symm eq]
          omega
  simpa [tags] using each (List.range (tagCount i))

private theorem tagAnchorPosDegree {n : Nat} (i j : Fin n) :
    degree (tags i) (pos (.anchor j)) = 0 := by
  have each (rows : List Nat) :
      degree (rows.map fun k => [neg (.anchor i), pos (.tag i k)]) (pos (.anchor j)) = 0 := by
    induction rows with
    | nil => rfl
    | cons k rows ih =>
        rw [List.map_cons, degreeCons, ih]
        simp [neg, pos]
  exact each _

private def extraNeg : Option Bool → Nat
  | some false => 0
  | _ => 1

private def extraPos : Option Bool → Nat
  | some true => 0
  | _ => 1

private def undecided : Option Bool → Nat
  | none => 1
  | some _ => 0

private theorem blockNegDegree {n : Nat} (i : Fin n) (v : Vertex n) (s : Option Bool) :
    degree (block i s) (neg v) =
      if v = .anchor i then tagCount i + extraNeg s
      else if v = .selector i then undecided s else 0 := by
  unfold block
  rw [degreeAppend, degreeCons, tagNegDegree]
  have stemZero : (stem i).count (neg v) = 0 := by simp [stem, neg, pos]
  rw [stemZero, Nat.zero_add]
  have chosen :
      degree (choice i s) (neg v) =
        if v = .anchor i then extraNeg s else if v = .selector i then undecided s else 0 := by
    cases s with
    | none =>
        cases v <;> simp [degree, choice, markerClause, neg, pos, List.count_cons,
          extraNeg, undecided] <;> (try split <;> simp_all) <;> exact fun eq => ‹¬_› eq.symm
    | some b =>
        cases b <;> cases v <;> simp [degree, choice, markerClause, neg, pos, List.count_cons,
          extraNeg, undecided] <;> (try split <;> simp_all) <;> exact fun eq => ‹¬_› eq.symm
  rw [chosen]
  by_cases h : v = .anchor i <;> simp [h]

private theorem blockAnchorPosDegree {n : Nat} (i j : Fin n) (s : Option Bool) :
    degree (block i s) (pos (.anchor j)) = if i = j then 1 + extraPos s else 0 := by
  unfold block
  rw [degreeAppend, degreeCons, tagAnchorPosDegree, Nat.add_zero]
  have base : (stem i).count (pos (.anchor j)) = if i = j then 1 else 0 := by
    simp [stem, List.count_cons, pos]
  have chosen : degree (choice i s) (pos (.anchor j)) = if i = j then extraPos s else 0 := by
    cases s with
    | none => simp [choice, markerClause, degree, extraPos, List.count_cons, pos, neg]
    | some b =>
        cases b <;> simp [choice, markerClause, degree, extraPos, List.count_cons, pos]
  simp [base, chosen]
  split <;> simp_all

private theorem tailNegBound {n : Nat} (v : Vertex n) :
    degree (bridge n :: core n) (neg v) ≤ 2 := by
  cases v <;> simp [degree, bridge, core, pos, neg]

private theorem anchorNeg {n : Nat} (s : State n) (i : Fin n) :
    degree (residual s) (neg (.anchor i)) = tagCount i + extraNeg (s i) := by
  have tail : degree (bridge n :: core n) (neg (.anchor i)) = 0 := by
    simp [degree, bridge, core, pos, neg]
  unfold residual
  rw [degreeAppend, tail, Nat.add_zero, degreeFlatMap]
  have reduce (j : Fin n) : degree (block j (s j)) (neg (.anchor i)) =
      if j = i then tagCount i + extraNeg (s i) else 0 := by
    rw [blockNegDegree]
    by_cases same : j = i
    · subst j
      simp
    · simp [same, Ne.symm same]
  simp only [reduce]
  simpa [List.mem_finRange] using sumSingle (List.finRange n) (List.nodup_finRange n)
    i (tagCount i + extraNeg (s i))

private theorem anchorPos {n : Nat} (s : State n) (i : Fin n) :
    degree (residual s) (pos (.anchor i)) = 1 + extraPos (s i) := by
  have tail : degree (bridge n :: core n) (pos (.anchor i)) = 0 := by
    simp [degree, bridge, core, pos, neg]
  unfold residual
  rw [degreeAppend, tail, Nat.add_zero, degreeFlatMap]
  have reduce (j : Fin n) : degree (block j (s j)) (pos (.anchor i)) =
      if j = i then 1 + extraPos (s i) else 0 := by
    rw [blockAnchorPosDegree]
    by_cases same : j = i <;> simp [same]
  simp only [reduce]
  simpa [List.mem_finRange] using sumSingle (List.finRange n) (List.nodup_finRange n)
    i (1 + extraPos (s i))

private theorem notAnchorSmall {n : Nat} (s : State n) (v : Vertex n)
    (notAnchor : ∀ i, v ≠ .anchor i) :
    degree (residual s) (neg v) ≤ 2 := by
  unfold residual
  rw [degreeAppend, degreeFlatMap]
  have zeroWhen (notSelector : ∀ i, v ≠ .selector i) :
      (List.map (fun x => degree (block x (s x)) (neg v)) (List.finRange n)).sum = 0 := by
    simp only [blockNegDegree, if_neg (notAnchor _), if_neg (notSelector _), sumZeros]
  cases v with
  | selector i =>
      have tail : degree (bridge n :: core n) (neg (.selector i)) = 0 := by
        simp [degree, bridge, core, pos, neg]
      rw [tail, Nat.add_zero]
      have reduce (j : Fin n) :
          degree (block j (s j)) (neg (.selector i)) = if j = i then undecided (s i) else 0 := by
        rw [blockNegDegree]
        by_cases same : j = i
        · subst j; simp
        · simp [same, Ne.symm same]
      simp only [reduce]
      have count := sumSingle (List.finRange n) (List.nodup_finRange n) i (undecided (s i))
      simp only [List.mem_finRange, if_true] at count
      rw [count]
      cases s i <;> simp [undecided]
  | anchor i => exact False.elim (notAnchor i rfl)
  | marker _ => rw [zeroWhen (by simp), Nat.zero_add]; exact tailNegBound _
  | tag _ _ => rw [zeroWhen (by simp), Nat.zero_add]; exact tailNegBound _
  | hub => rw [zeroWhen (by simp), Nat.zero_add]; exact tailNegBound _
  | conflictA => rw [zeroWhen (by simp), Nat.zero_add]; exact tailNegBound _
  | conflictB => rw [zeroWhen (by simp), Nat.zero_add]; exact tailNegBound _

/-- This deliberately forgets clause and literal order, and even the
    assignment of occurrences to clauses. Any usual sign-preserving
    variable renaming of a CNF induces such a tuple of occurrences. -/
def OccurrenceRenaming {n : Nat} (f g : Formula n) : Prop :=
  ∃ r : Vertex n → Vertex n, Function.Injective r ∧
    (f.flatten.map (fun l : Lit n => (r l.1, l.2))).Perm g.flatten

inductive ClausePermutations {n : Nat} : Formula n → Formula n → Prop
  | nil : ClausePermutations [] []
  | next {c d : Clause n} {f g : Formula n} :
      c.Perm d → ClausePermutations f g → ClausePermutations (c :: f) (d :: g)

/-- A variable renaming may also reorder clauses and reorder the literals
    in every clause. This is the ordinary multiplicity-preserving syntax
    of labelled CNF isomorphism. -/
def FormulaRenaming {n : Nat} (f g : Formula n) : Prop :=
  ∃ r : Vertex n → Vertex n, Function.Injective r ∧ ∃ ordered : Formula n,
    (f.map fun c => c.map fun l => (r l.1, l.2)).Perm ordered ∧ ClausePermutations ordered g

private theorem permFlatten {n : Nat} {f g : Formula n} (order : f.Perm g) :
    f.flatten.Perm g.flatten := by
  induction order with
  | nil => exact .nil
  | cons _ _ ih => exact .append (.refl _) ih
  | swap a b rest =>
      simp only [List.flatten_cons, ← List.append_assoc]
      exact .append (List.perm_append_comm : (b ++ a).Perm (a ++ b)) (.refl _)
  | trans _ _ left right => exact left.trans right

private theorem innerPermFlatten {n : Nat} {f g : Formula n} (order : ClausePermutations f g) :
    f.flatten.Perm g.flatten := by
  induction order with
  | nil => exact .nil
  | next head _ tail => exact .append head tail

theorem formulaRenamingPreservesOccurrences {n : Nat} {f g : Formula n}
    (iso : FormulaRenaming f g) : OccurrenceRenaming f g := by
  obtain ⟨r, inj, ordered, outer, inner⟩ := iso
  refine ⟨r, inj, ?_⟩
  have merged := (permFlatten outer).trans (innerPermFlatten inner)
  have commute (clauses : Formula n) :
      (clauses.map fun c => c.map fun l => (r l.1, l.2)).flatten =
        clauses.flatten.map (fun l : Lit n => (r l.1, l.2)) := by
    induction clauses with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  rw [commute] at merged
  exact merged

def Satisfiable {n : Nat} (f : Formula n) : Prop :=
  ∃ assignment, Satisfies assignment f

/-- Independent components can be solved separately. -/
theorem componentSatisfiable {n : Nat} {f g : Formula n}
    (disjoint : ∀ v, Occurs f v → ¬ Occurs g v) :
    Satisfiable (f ++ g) ↔ Satisfiable f ∧ Satisfiable g := by
  classical
  constructor
  · rintro ⟨a, model⟩
    exact ⟨⟨a, fun c hc => model c (List.mem_append.mpr (.inl hc))⟩,
      ⟨a, fun c hc => model c (List.mem_append.mpr (.inr hc))⟩⟩
  · rintro ⟨⟨a, ma⟩, ⟨b, mb⟩⟩
    let joined (v : Vertex n) := if Occurs f v then a v else b v
    refine ⟨joined, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨l, hl, yes⟩ := ma c left
      exact ⟨l, hl, by
        have seen : Occurs f l.1 := ⟨c, left, l.2, hl⟩
        simpa [joined, seen] using yes⟩
    · obtain ⟨l, hl, yes⟩ := mb c right
      exact ⟨l, hl, by
        have seen : ¬ Occurs f l.1 := fun h => disjoint _ h ⟨c, right, l.2, hl⟩
        simpa [joined, seen] using yes⟩

private theorem innerPermSatisfies {n : Nat} {f g : Formula n}
    (order : ClausePermutations f g) (a : Vertex n → Bool) :
    Satisfies a f ↔ Satisfies a g := by
  have consModel (c : Clause n) (tail : Formula n) :
      Satisfies a (c :: tail) ↔ (∃ l ∈ c, a l.1 = l.2) ∧ Satisfies a tail := by
    constructor
    · intro model
      exact ⟨model _ List.mem_cons_self, fun d mem => model d (List.mem_cons_of_mem _ mem)⟩
    · rintro ⟨head, rest⟩ d hd
      rcases List.mem_cons.mp hd with rfl | earlier
      · exact head
      · exact rest d earlier
  induction order with
  | nil => rfl
  | @next c d f g head _ ih =>
      constructor
      · intro model
        obtain ⟨⟨l, hl, yes⟩, rest⟩ := (consModel c f).mp model
        exact (consModel d g).mpr ⟨⟨l, head.mem_iff.mp hl, yes⟩, ih.mp rest⟩
      · intro model
        obtain ⟨⟨l, hl, yes⟩, rest⟩ := (consModel d g).mp model
        exact (consModel c f).mpr ⟨⟨l, head.mem_iff.mpr hl, yes⟩, ih.mpr rest⟩

theorem formulaRenamingSatisfiable {n : Nat} {f g : Formula n}
    (iso : FormulaRenaming f g) : Satisfiable f ↔ Satisfiable g := by
  classical
  obtain ⟨r, injective, ordered, outer, inner⟩ := iso
  let encode (l : Lit n) : Lit n := (r l.1, l.2)
  have mappedModel (a : Vertex n → Bool) :
      Satisfies a (f.map (List.map encode)) ↔ Satisfies (fun v => a (r v)) f := by
    constructor
    · intro model c hc
      obtain ⟨l, hl, yes⟩ := model _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      obtain ⟨preimage, member, rfl⟩ := List.mem_map.mp hl
      exact ⟨preimage, member, yes⟩
    · intro model c hc
      obtain ⟨prior, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l, hl, yes⟩ := model prior hp
      exact ⟨encode l, List.mem_map.mpr ⟨l, hl, rfl⟩, yes⟩
  have reordered (a : Vertex n → Bool) : Satisfies a (f.map (List.map encode)) ↔ Satisfies a g := by
    apply Iff.trans _ (innerPermSatisfies inner a)
    constructor
    · exact fun model c hc => model c (outer.mem_iff.mpr hc)
    · exact fun model c hc => model c (outer.mem_iff.mp hc)
  constructor
  · rintro ⟨a, model⟩
    let lift (v : Vertex n) := if h : ∃ u, r u = v then a h.choose else false
    have agrees (v : Vertex n) : lift (r v) = a v := by
      have witness : ∃ u, r u = r v := ⟨v, rfl⟩
      have eq : witness.choose = v := injective witness.choose_spec
      simp [lift, witness, eq]
    exact ⟨lift, (reordered lift).mp ((mappedModel lift).mpr (by simpa [agrees] using model))⟩
  · rintro ⟨a, model⟩
    exact ⟨fun v => a (r v), (mappedModel a).mp ((reordered a).mpr model)⟩

private theorem mapCount {n : Nat} (r : Vertex n → Vertex n) (inj : Function.Injective r)
    (v : Vertex n) (sign : Bool) (lits : List (Lit n)) :
    (lits.map (fun l : Lit n => (r l.1, l.2))).count (r v, sign) = lits.count (v, sign) := by
  have same (l : Lit n) : ((r l.1, l.2) == (r v, sign)) = (l == (v, sign)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Prod.mk.injEq]
    constructor
    · intro h
      exact Prod.ext (inj h.1) h.2
    · intro h
      subst l
      exact ⟨rfl, rfl⟩
  induction lits with
  | nil => rfl
  | cons l lits ih =>
      simp only [List.map_cons, List.count_cons, same l, ih]

theorem residualsDistinctUnderRenaming {n : Nat} {s t : State n}
    (iso : OccurrenceRenaming (residual s) (residual t)) : s = t := by
  obtain ⟨r, inj, perm⟩ := iso
  have preserved (v : Vertex n) (sign : Bool) :
      degree (residual s) (v, sign) = degree (residual t) (r v, sign) := by
    have count := perm.count_eq (r v, sign)
    rw [mapCount r inj] at count
    simpa only [degree, List.count_flatten] using count
  funext i
  have negative := preserved (.anchor i) false
  change degree (residual s) (neg (.anchor i)) = degree (residual t) (neg (r (.anchor i))) at negative
  have identified : ∃ j, r (.anchor i) = .anchor j := by
    classical
    apply Classical.byContradiction
    intro no
    have small := notAnchorSmall t (r (.anchor i)) (fun j eq => no ⟨j, eq⟩)
    rw [← negative, anchorNeg] at small
    simp [tagCount] at small
    omega
  obtain ⟨j, atAnchor⟩ := identified
  rw [atAnchor, anchorNeg, anchorNeg] at negative
  have bitLe (state : Option Bool) : extraNeg state ≤ 1 := by
    cases state with
    | none => decide
    | some b => cases b <;> decide
  have ij : i = j := by
    apply Fin.ext
    have first := bitLe (s i)
    have second := bitLe (t j)
    unfold tagCount at negative
    omega
  subst j
  have positive := preserved (.anchor i) true
  change degree (residual s) (pos (.anchor i)) = degree (residual t) (pos (r (.anchor i))) at positive
  rw [atAnchor, anchorPos, anchorPos] at positive
  have matchNeg : extraNeg (s i) = extraNeg (t i) := by omega
  have matchPos : extraPos (s i) = extraPos (t i) := by omega
  cases left : s i with
  | none =>
      cases right : t i with
      | none => rfl
      | some b => cases b <;> simp_all [extraNeg, extraPos]
  | some b =>
      cases right : t i with
      | none => cases b <;> simp_all [extraNeg, extraPos]
      | some c => cases b <;> cases c <;> simp_all [extraNeg, extraPos]

theorem connectedResidualsClauseBound {n : Nat} (s : State n) :
    (residual s).length ≤ n * (2 * n + 7) + 5 := by
  have blockBound (i : Fin n) : (block i (s i)).length ≤ 2 * n + 7 := by
    have inside := i.isLt
    cases s i <;> simp [block, tags, choice, tagCount] <;> omega
  have count (xs : List (Fin n)) : (xs.flatMap fun i => block i (s i)).length ≤
      xs.length * (2 * n + 7) := by
    induction xs with
    | nil => simp
    | cons i tail ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h := blockBound i
        omega
  have bound := count (List.finRange n)
  simp only [List.length_finRange] at bound
  unfold residual
  rw [List.length_append]
  have tail : (bridge n :: core n).length = 5 := rfl
  rw [tail]
  omega

def SoundCanonicalKey {n : Nat} {Key : Type} (key : Formula n → Key) : Prop :=
  ∀ f g, key f = key g → OccurrenceRenaming f g

structure ClosedRenamedCache {Key : Type} (n : Nat) (key : Formula n → Key) (keys : List Key) : Prop where
  initial : key (residual (root n)) ∈ keys
  successors : ∀ s, key (residual s) ∈ keys → (∃ i, s i = none) →
    ∃ i, s i = none ∧ key (residual (setBit s i false)) ∈ keys ∧
      key (residual (setBit s i true)) ∈ keys

/-- Even after decomposition and variable renaming, a selector-first
    exhaustive search has at least 2^n keys on this connected family. -/
theorem exponentialRenamedKeys {n : Nat} {Key : Type} {key : Formula n → Key}
    {keys : List Key} (sound : SoundCanonicalKey key)
    (cache : ClosedRenamedCache n key keys) : 2 ^ n ≤ keys.length := by
  let assignments := SatResolutionDag.GuardFamily.assignments n
  let label := fun bits : Fin n → Bool => key (residual (complete bits))
  have completeInCache (bits : Fin n → Bool) : label bits ∈ keys :=
    SatNeuralCache.reachesUnderPolicy cache.initial cache.successors bits
  have unique : (assignments.map label).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (SatResolutionDag.GuardFamily.assignments_nodup n)).imp
    intro a b unequal eq
    have same := residualsDistinctUnderRenaming (sound _ _ eq)
    apply unequal
    funext i
    exact Option.some.inj (congrFun same i)
  have inCache : assignments.map label ⊆ keys := by
    intro k hk
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hk
    exact completeInCache bits
  simpa [assignments, SatResolutionDag.GuardFamily.assignments_length] using
    unique.length_le_of_subset inCache

theorem exponentialRenamedProbes {n : Nat} {Key : Type}
    {key : Formula n → Key} {pool keys : List Key} {localWork comparison probes work : Nat}
    (sound : SoundCanonicalKey key) (cache : ClosedRenamedCache n key keys)
    (run : SatNeuralCache.CacheRun pool localWork comparison 0 probes work keys) :
    2 ^ n ≤ probes :=
  Nat.le_trans (exponentialRenamedKeys sound cache) run.accounting.2.2.1

#print axioms actualResidual
#print axioms connected
#print axioms componentSatisfiable
#print axioms formulaRenamingSatisfiable
#print axioms formulaRenamingPreservesOccurrences
#print axioms residualsDistinctUnderRenaming
#print axioms exponentialRenamedKeys
#print axioms exponentialRenamedProbes

end SatRenamingCache
