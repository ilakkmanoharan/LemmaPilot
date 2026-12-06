import SatTseitinCache

namespace SatTseitinGirth

open SatTseitinCache

/-- Edges on which the two assignments differ, in the original order. -/
def disagreement {V : Type} : List (Edge V) → List Bool → List Bool → List (Edge V)
  | e :: es, x :: xs, y :: ys =>
    if x == y then disagreement es xs ys else e :: disagreement es xs ys
  | _, _, _ => []

theorem disagreement_sublist {V : Type} (es : List (Edge V)) (xs ys : List Bool) :
    (disagreement es xs ys).Sublist es := by
  induction es generalizing xs ys with
  | nil => exact .slnil
  | cons e es ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      cases ys with
      | nil => exact List.nil_sublist _
      | cons y ys =>
        by_cases h : x = y
        · simpa [disagreement, h] using (ih xs ys).cons e
        · simpa [disagreement, h] using (ih xs ys).cons_cons e

theorem disagreement_empty {V : Type} {es : List (Edge V)} {xs ys : List Bool}
    (hx : xs.length = es.length) (hy : ys.length = es.length)
    (empty : disagreement es xs ys = []) : xs = ys := by
  induction es generalizing xs ys with
  | nil => simp_all
  | cons e es ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        by_cases h : x = y
        · subst y
          exact congrArg (x :: ·) (ih (by simpa using hx) (by simpa using hy)
            (by simpa [disagreement] using empty))
        · simp [disagreement, h] at empty

/-- The boundary of the disagreement is the XOR of the two boundaries. -/
theorem disagreement_parity {V : Type} [DecidableEq V] (es : List (Edge V))
    {xs ys : List Bool} (hx : xs.length = es.length) (hy : ys.length = es.length)
    (v : V) :
    parity (allBits (disagreement es xs ys) true) v =
      xor (parity (es.zip xs) v) (parity (es.zip ys) v) := by
  induction es generalizing xs ys with
  | nil => rfl
  | cons e es ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have tail := ih (by simpa using hx) (by simpa using hy)
        have keep (a b c : Bool) : xor (xor a b) (xor a c) = xor b c := by
          cases a <;> cases b <;> cases c <;> rfl
        have flipLeft (a b c : Bool) : xor a (xor b c) = xor (xor a b) c := by
          cases a <;> cases b <;> cases c <;> rfl
        have flipRight (a b c : Bool) : xor a (xor b c) = xor b (xor a c) := by
          cases a <;> cases b <;> cases c <;> rfl
        have consParity (e : Edge V) (bit : Bool) (fixed : List (Edge V × Bool)) :
            parity ((e, bit) :: fixed) v = xor (bit && hit e v) (parity fixed v) := rfl
        simp only [allBits] at tail
        cases x <;> cases y
        · simpa [disagreement, allBits, consParity] using tail
        · simpa [disagreement, allBits, consParity, tail] using
            flipRight (hit e v) (parity (es.zip xs) v) (parity (es.zip ys) v)
        · simpa [disagreement, allBits, consParity, tail] using
            flipLeft (hit e v) (parity (es.zip xs) v) (parity (es.zip ys) v)
        · simpa [disagreement, allBits, consParity, tail] using
            (keep (hit e v) (parity (es.zip xs) v) (parity (es.zip ys) v)).symm

def EvenSupport {V : Type} [DecidableEq V] (es : List (Edge V)) : Prop :=
  ∀ v, parity (allBits es true) v = false

theorem charge_collision_iff {V : Type} [DecidableEq V] {es : List (Edge V)}
    (charge : V → Bool) {xs ys : List Bool} (hx : xs.length = es.length)
    (hy : ys.length = es.length) :
    chargeAfter charge (es.zip xs) = chargeAfter charge (es.zip ys) ↔
      EvenSupport (disagreement es xs ys) := by
  unfold EvenSupport
  rw [funext_iff]
  simp only [chargeAfter, disagreement_parity es hx hy]
  constructor <;> intro h v <;> have eq := h v <;>
    cases hc : charge v <;> cases h₁ : parity (es.zip xs) v <;>
    cases h₂ : parity (es.zip ys) v <;> simp_all

/-- The cycle-space distance is at least g when every nonempty
zero-boundary edge sublist has length at least g. -/
def EvenSupportDistanceAtLeast {V : Type} [DecidableEq V] (graph : List (Edge V))
    (g : Nat) : Prop :=
  ∀ support, support.Sublist graph → support ≠ [] → EvenSupport support →
    g ≤ support.length

theorem collision_requires_distance {V : Type} [DecidableEq V]
    {graph es : List (Edge V)} {g : Nat} (distance : EvenSupportDistanceAtLeast graph g)
    (inside : es.Sublist graph) (charge : V → Bool)
    {xs ys : List Bool} (hx : xs.length = es.length) (hy : ys.length = es.length)
    (different : xs ≠ ys)
    (same : chargeAfter charge (es.zip xs) = chargeAfter charge (es.zip ys)) :
    g ≤ (disagreement es xs ys).length :=
  distance _ ((disagreement_sublist es xs ys).trans inside)
    (fun empty => different (disagreement_empty hx hy empty))
    ((charge_collision_iff charge hx hy).mp same)

theorem below_distance_injective {V : Type} [DecidableEq V]
    {graph es : List (Edge V)} {g : Nat} (distance : EvenSupportDistanceAtLeast graph g)
    (inside : es.Sublist graph) (short : es.length < g) (charge : V → Bool)
    {xs ys : List Bool} (hx : xs.length = es.length) (hy : ys.length = es.length)
    (same : chargeAfter charge (es.zip xs) = chargeAfter charge (es.zip ys)) :
    xs = ys := by
  by_cases h : xs = ys
  · exact h
  · have lower := collision_requires_distance distance inside charge hx hy h same
    have upper := (disagreement_sublist es xs ys).length_le
    omega

theorem below_distance_count {V : Type} [DecidableEq V]
    {graph es : List (Edge V)} {g : Nat} (distance : EvenSupportDistanceAtLeast graph g)
    (inside : es.Sublist graph) (short : es.length < g) (charge : V → Bool) :
    (labelledCharges es charge).Nodup ∧
      (labelledCharges es charge).length = 2 ^ es.length := by
  refine ⟨?_, by simp [labelledCharges, SatResolutionDag.GuardFamily.assignments_length]⟩
  rw [labelledCharges, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp
    (SatResolutionDag.GuardFamily.assignments_nodup _)).imp
  intro x y different same
  have words := below_distance_injective distance inside short charge
    (by simp) (by simp) same
  apply different
  funext i
  have atIndex := congrArg (fun l : List Bool => l[i.val]?) words
  simpa using atIndex

/-- The list of consecutive edges along a vertex walk. -/
def walkEdges {V : Type} (start : V) : List V → List (Edge V)
  | [] => []
  | next :: rest => (start, next) :: walkEdges next rest

def walkEnd {V : Type} (start : V) : List V → V
  | [] => start
  | next :: rest => walkEnd next rest

theorem walk_boundary {V : Type} [DecidableEq V] (start : V) (rest : List V) (v : V) :
    parity (allBits (walkEdges start rest) true) v = hit (start, walkEnd start rest) v := by
  induction rest generalizing start with
  | nil =>
    change false = xor (decide (start = v)) (decide (start = v))
    cases decide (start = v) <;> rfl
  | cons next rest ih =>
    change xor (hit (start,next) v) (parity (allBits (walkEdges next rest) true) v) =
      hit (start, walkEnd next rest) v
    rw [ih]
    have cancel (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
      cases a <;> cases b <;> cases c <;> rfl
    exact cancel _ _ _

theorem closed_walk_even {V : Type} [DecidableEq V] (start : V) (rest : List V)
    (closed : walkEnd start rest = start) : EvenSupport (walkEdges start rest) := by
  intro v
  rw [walk_boundary, closed]
  simp [hit]

/-- A fixed cubic 32-vertex fixture used in the paired CNF trace. -/
def fixtureEdges : List (Edge Nat) :=
  [(0,8), (0,23), (0,29), (1,15), (1,24), (1,29), (2,7), (2,21),
    (2,30), (3,4), (3,8), (3,16), (4,6), (4,19), (5,6), (5,9),
    (5,31), (6,25), (7,11), (7,22), (8,18), (9,27), (9,28), (10,14),
    (10,22), (10,24), (11,12), (11,23), (12,15), (12,28), (13,16), (13,21),
    (13,28), (14,17), (14,26), (15,31), (16,31), (17,23), (17,30), (18,20),
    (18,25), (19,20), (19,30), (20,27), (21,24), (22,27), (25,26), (26,29)]

def fixtureCycle : List (Edge Nat) :=
  [(3,4), (4,6), (5,6), (5,31), (16,31), (3,16)]

def fixtureSpokes : List (Edge Nat) :=
  [(4,19), (6,25), (5,9), (15,31), (3,8), (13,16)]

def fixtureEncode (edges : List (Edge Nat)) : FruchtCNF :=
  (List.range 32).flatMap fun v => parityCNF (edges.filter fun e => hit e v) (v == 0)

def fixtureHistory (bit : Bool) : Option FruchtCNF := do
  let f := cnfAssign (fixtureEncode fixtureEdges) ((3,4), bit)
  let f ← forcedAssign (cnfAssign f ((4,6), bit)) ((4,19), false)
  let f ← forcedAssign (cnfAssign f ((5,6), bit)) ((6,25), false)
  let f ← forcedAssign (cnfAssign f ((5,31), bit)) ((5,9), false)
  let f ← forcedAssign (cnfAssign f ((16,31), bit)) ((15,31), false)
  let f ← forcedAssign (cnfAssign f ((3,16), bit)) ((3,8), false)
  forcedAssign f ((13,16), false)

def fixtureResidual : FruchtCNF :=
  fixtureEncode (fixtureEdges.filter fun e => !(fixtureCycle ++ fixtureSpokes).contains e)

theorem fixtureCNFCollision (bit : Bool) :
    fixtureHistory bit = some fixtureResidual := by
  cases bit <;> decide

theorem fixtureResidualStable :
    fixtureResidual.all (fun c => decide (2 ≤ c.length)) = true := by
  decide

#print axioms charge_collision_iff
#print axioms below_distance_count
#print axioms closed_walk_even
#print axioms fixtureCNFCollision

end SatTseitinGirth
