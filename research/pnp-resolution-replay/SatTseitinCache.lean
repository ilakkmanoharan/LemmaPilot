import SatCacheFrontier

namespace SatTseitinCache

abbrev Edge (V : Type) := V × V

/-- A true edge flips the charge at each of its two endpoints. -/
def hit {V : Type} [DecidableEq V] (e : Edge V) (v : V) : Bool :=
  xor (decide (e.1 = v)) (decide (e.2 = v))

def parity {V : Type} [DecidableEq V] (es : List (Edge V × Bool)) (v : V) : Bool :=
  (es.map fun (e, bit) => bit && hit e v).foldr xor false

def chargeAfter {V : Type} [DecidableEq V] (charge : V → Bool)
    (fixed : List (Edge V × Bool)) (v : V) : Bool :=
  xor (charge v) (parity fixed v)

theorem parity_append {V : Type} [DecidableEq V] (xs ys : List (Edge V × Bool)) (v : V) :
    parity (xs ++ ys) v = xor (parity xs v) (parity ys v) := by
  induction xs with
  | nil => simp [parity]
  | cons e tail ih =>
    change xor (e.2 && hit e.1 v) (parity (tail ++ ys) v) =
      xor (xor (e.2 && hit e.1 v) (parity tail v)) (parity ys v)
    rw [ih, Bool.xor_assoc]

/-- Simultaneous restriction of the parity equations. The residual
graph retains the free edges and each charge absorbs its fixed edges. -/
theorem restrictParity {V : Type} [DecidableEq V]
    (charge : V → Bool) (fixed free : List (Edge V × Bool)) :
    (∀ v, parity (fixed ++ free) v = charge v) ↔
      (∀ v, parity free v = chargeAfter charge fixed v) := by
  have xorLaw (a b c : Bool) : xor a b = c ↔ b = xor c a := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [parity_append, chargeAfter, xorLaw]


/-- A degree-one equation forces its incident variable. This is exactly
the unit clause left by a degree-one parity block. -/
theorem leafPropagates {V : Type} [DecidableEq V]
    (e : Edge V) (v : V) (bit charge : Bool) (incident : hit e v = true) :
    parity [(e, bit)] v = charge ↔ bit = charge := by
  simp [parity, incident]

def allBits {V : Type} (es : List (Edge V)) (bit : Bool) : List (Edge V × Bool) :=
  es.map fun e => (e, bit)

private theorem parity_zero {V : Type} [DecidableEq V] (es : List (Edge V)) (v : V) :
    parity (allBits es false) v = false := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [parity, allBits] using ih

/-- Switching all three edges of a triangle has zero boundary. -/
theorem triangle_zero {V : Type} [DecidableEq V] (a b c v : V) :
    parity (allBits [(a,b),(b,c),(c,a)] true) v = false := by
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc : c = v <;>
    simp [parity, allBits, hit, ha, hb, hc]

/-- Both histories can be continued by the same assignments. The
remaining parity blocks have identical charges even with fixed names. -/
theorem triangle_cache_collision {V : Type} [DecidableEq V] (a b c : V)
    (charge : V → Bool) (more : List (Edge V × Bool)) :
    chargeAfter charge (allBits [(a,b),(b,c),(c,a)] false ++ more) =
    chargeAfter charge (allBits [(a,b),(b,c),(c,a)] true ++ more) := by
  funext v
  simp [chargeAfter, parity_append, parity_zero, triangle_zero]

/-- The nonzero boundary at a pivot distinguishes the two choices for
its edge after any choices for the rest of the fixed edge set. -/
inductive PivotOrder {V : Type} [DecidableEq V] : List (Edge V) → Prop where
  | nil : PivotOrder []
  | cons {e rest} (v : V) (incident : hit e v = true)
      (absent : ∀ f ∈ rest, hit f v = false) (smaller : PivotOrder rest) :
      PivotOrder (e :: rest)

private theorem foldAbsent {V : Type} [DecidableEq V] {es : List (Edge V)}
    (v : V) (absent : ∀ e ∈ es, hit e v = false) (bits : List Bool) :
    parity (es.zip bits) v = false := by
  induction es generalizing bits with
  | nil => rfl
  | cons e es ih =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      have first := absent e (by simp)
      change xor (b && hit e v) (parity (es.zip bs) v) = false
      rw [first, ih (fun f hf => absent f (by simp [hf]))]
      cases b <;> rfl

/-- Every distinct assignment on a fixed forest gives a distinct labelled
charge vector, provided the edge order successively removes a leaf. -/
theorem pivotOrder_injective {V : Type} [DecidableEq V] {es : List (Edge V)}
    (order : PivotOrder es) {xs ys : List Bool}
    (lx : xs.length = es.length) (ly : ys.length = es.length)
    (same : parity (es.zip xs) = parity (es.zip ys)) : xs = ys := by
  induction order generalizing xs ys with
  | nil => simp_all
  | @cons e rest v incident absent smaller ih =>
    cases xs with
    | nil => simp at lx
    | cons x xs =>
      cases ys with
      | nil => simp at ly
      | cons y ys =>
        have atPivot := congrFun same v
        change xor (x && hit e v) (parity (rest.zip xs) v) =
          xor (y && hit e v) (parity (rest.zip ys) v) at atPivot
        rw [incident, foldAbsent v absent xs, foldAbsent v absent ys] at atPivot
        have xy : x = y := by simpa using atPivot
        subst y
        congr 1
        apply ih (by simpa using lx) (by simpa using ly)
        funext w
        have sw := congrFun same w
        change xor (x && hit e w) (parity (rest.zip xs) w) =
          xor (x && hit e w) (parity (rest.zip ys) w) at sw
        cases x <;> cases hit e w <;> simp_all

def labelledCharges {V : Type} [DecidableEq V] (es : List (Edge V))
    (charge : V → Bool) : List (V → Bool) :=
  (SatResolutionDag.GuardFamily.assignments es.length).map
    (fun bits => chargeAfter charge (es.zip (List.ofFn bits)))

theorem labelledCharges_count {V : Type} [DecidableEq V] {es : List (Edge V)}
    (charge : V → Bool) (order : PivotOrder es) :
    (labelledCharges es charge).Nodup ∧
      (labelledCharges es charge).length = 2 ^ es.length := by
  refine ⟨?_, by simp [labelledCharges, SatResolutionDag.GuardFamily.assignments_length]⟩
  rw [labelledCharges, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp
    (SatResolutionDag.GuardFamily.assignments_nodup _)).imp
  intro x y different same
  have boundary : parity (es.zip (List.ofFn x)) = parity (es.zip (List.ofFn y)) := by
    funext v
    have localEq := congrFun same v
    change xor (charge v) (parity (es.zip (List.ofFn x)) v) =
      xor (charge v) (parity (es.zip (List.ofFn y)) v) at localEq
    cases charge v <;> simp_all
  have words := pivotOrder_injective order (by simp) (by simp) boundary
  apply different
  funext i
  have atIndex := congrArg (fun l : List Bool => l[i.val]?) words
  simpa using atIndex

def frucht : List (Edge Nat) :=
  [(0,1), (0,6), (0,7), (1,2), (1,7), (2,3), (2,8), (3,4), (3,9),
    (4,5), (4,9), (5,6), (5,10), (6,10), (7,11), (8,9), (8,11), (10,11)]

abbrev Residual := List (Edge Nat) × List Nat

def adjacent (v w : Fin 12) : Bool :=
  frucht.contains (v.val, w.val) || frucht.contains (w.val, v.val)

def inTriangle (v : Fin 12) : Bool :=
  (List.finRange 12).any fun a => (List.finRange 12).any fun b =>
    adjacent v a && adjacent a b && adjacent b v

def neighborHas (colors : Fin 12 → Nat) (v : Fin 12) (color : Nat) : Bool :=
  (List.finRange 12).any fun w => adjacent v w && colors w == color

def stages : List (List Nat) :=
  [[1,1,0,1,1,1,1,1,0,1,1,0],
   [2,1,0,1,2,2,2,1,0,1,1,0],
   [3,1,0,1,3,3,3,1,0,1,2,0],
   [4,2,0,2,4,5,5,2,0,2,3,1],
   [6,3,1,3,6,7,7,4,0,3,5,2],
   [8,5,1,4,9,10,10,6,0,3,7,2],
   [8,5,1,4,9,11,10,6,0,3,7,2]]

def vertexColor (step : Nat) (v : Fin 12) : Nat :=
  ((stages[step]?).getD [])[v.val]?.getD 0

private theorem baseColors : ∀ v : Fin 12, vertexColor 0 v = (inTriangle v).toNat := by
  decide

private theorem refinementCertificate :
    ∀ (step : Fin 6) (v w : Fin 12),
      vertexColor step.val v = vertexColor step.val w →
      (∀ c : Fin 12, neighborHas (vertexColor step.val) v c.val =
        neighborHas (vertexColor step.val) w c.val) →
      vertexColor (step.val + 1) v = vertexColor (step.val + 1) w := by
  decide

private theorem distinctFinalColors :
    ∀ v w : Fin 12, vertexColor 6 v = vertexColor 6 w → v = w := by
  decide

/-- The explicit Frucht graph is rigid. A triangle predicate followed by
six refinements by sets of neighboring colors distinguishes all vertices. -/
theorem fruchtRigid (p : Fin 12 → Fin 12) (onto : Function.Surjective p)
    (preserve : ∀ v w, adjacent (p v) (p w) = adjacent v w) :
    ∀ v, p v = v := by
  have triangle (v : Fin 12) : inTriangle (p v) = inTriangle v := by
    rw [Bool.eq_iff_iff]
    simp only [inTriangle, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨a, b, h⟩
      obtain ⟨x, rfl⟩ := onto a
      obtain ⟨y, rfl⟩ := onto b
      exact ⟨x, y, by simpa only [preserve] using h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨p a, p b, by simpa only [preserve] using h⟩
  have invariant (step : Nat) (bound : step ≤ 6) (v : Fin 12) :
      vertexColor step (p v) = vertexColor step v := by
    induction step generalizing v with
    | zero => rw [baseColors, baseColors, triangle]
    | succ step ih =>
      apply refinementCertificate ⟨step, by omega⟩
      · exact ih (by omega) v
      · intro c
        have same (w : Fin 12) := ih (by omega) w
        rw [Bool.eq_iff_iff]
        simp only [neighborHas, List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨u, rfl⟩ := onto w
          exact ⟨u, by simpa only [preserve, same] using hw⟩
        · rintro ⟨w, hw⟩
          exact ⟨p w, by simpa only [preserve, same] using hw⟩
  exact fun v => distinctFinalColors (p v) v (invariant 6 (by decide) v)

def fruchtRemaining : List (Edge Nat) :=
  [(2,3), (2,8), (3,4), (3,9), (4,5), (4,9), (5,6), (5,10),
    (6,10), (8,9), (8,11), (10,11)]

def residualAdjacent (v w : Fin 12) : Bool :=
  fruchtRemaining.contains (v.val, w.val) || fruchtRemaining.contains (w.val, v.val)

inductive ReachFromThree : Fin 12 → Prop where
  | root : ReachFromThree 3
  | edge {v w} (prior : ReachFromThree v) (link : residualAdjacent v w = true) :
      ReachFromThree w

def explored : Nat → Fin 12 → Bool
  | 0, v => v == 3
  | fuel+1, v => explored fuel v || (List.finRange 12).any fun w =>
      explored fuel w && residualAdjacent w v

private theorem explored_sound (fuel : Nat) (v : Fin 12)
    (seen : explored fuel v = true) : ReachFromThree v := by
  induction fuel generalizing v with
  | zero =>
    have eq : v = 3 := by simpa [explored] using seen
    subst v
    exact .root
  | succ k ih =>
    simp only [explored, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at seen
    rcases seen with early | ⟨w, prior, link⟩
    · exact ih v early
    · exact .edge (ih w prior) link

private theorem connectedCertificate :
    ∀ v : Fin 12, (List.finRange 12).any (residualAdjacent v) = true →
      explored 5 v = true := by
  decide

theorem fruchtRemainingConnected (v : Fin 12)
    (occurs : (List.finRange 12).any (residualAdjacent v) = true) :
    ReachFromThree v :=
  explored_sound 5 v (connectedCertificate v occurs)

abbrev FruchtLit := Edge Nat × Bool
abbrev FruchtCNF := List (List FruchtLit)

/-- Truth-table CNF for an equation. The clause prefix excludes the
opposite fixed value if the remaining equation fails. -/
def parityCNF : List (Edge Nat) → Bool → FruchtCNF
  | [], odd => if odd then [[]] else []
  | e :: rest, odd =>
    (parityCNF rest odd).map ((e, true) :: ·) ++
    (parityCNF rest (!odd)).map ((e, false) :: ·)

def encode (state : Residual) : FruchtCNF :=
  (List.range 12).flatMap fun v =>
    parityCNF (state.1.filter fun e => hit e v) (state.2.contains v)

def cnfAssign (f : FruchtCNF) (lit : FruchtLit) : FruchtCNF :=
  f.filterMap fun clause =>
    if clause.contains lit then none
    else some (clause.filter (· != (lit.1, !lit.2)))

def forcedAssign (f : FruchtCNF) (lit : FruchtLit) : Option FruchtCNF :=
  if f.contains [lit] then some (cnfAssign f lit) else none

def tryCNFHistory (bit : Bool) : Option FruchtCNF := do
  let f := cnfAssign (encode (frucht, [3])) ((0,1), bit)
  let f := cnfAssign f ((1,7), bit)
  let f ← forcedAssign f ((1,2), false)
  let f := cnfAssign f ((0,7), bit)
  let f ← forcedAssign f ((0,6), false)
  forcedAssign f ((7,11), false)

theorem fruchtCNFCollision (bit : Bool) :
    tryCNFHistory bit = some (encode (fruchtRemaining, [3])) := by
  cases bit <;> decide

#print axioms restrictParity
#print axioms triangle_cache_collision
#print axioms pivotOrder_injective
#print axioms labelledCharges_count
#print axioms fruchtRigid
theorem noResidualUnitsOrConflict :
    (encode (fruchtRemaining, [3])).all (fun clause => decide (2 ≤ clause.length)) = true := by
  decide

#print axioms fruchtCNFCollision
#print axioms fruchtRemainingConnected

end SatTseitinCache
