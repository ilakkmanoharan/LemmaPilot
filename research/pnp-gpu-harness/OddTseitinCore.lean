import SatTseitinFibers

/-! Odd Tseitin as the core itself, and a bound using the parity of
each detached component rather than forgetting it entirely. -/

namespace OddTseitinCore

open SatTseitinCache SatTseitinFibers

def SatBy (a : Edge Nat → Bool) (f : FruchtCNF) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

def edgeXor (edges : List (Edge Nat)) (a : Edge Nat → Bool) : Bool :=
  (edges.map a).foldr xor false

private theorem parityCNFSound (edges : List (Edge Nat)) (a : Edge Nat → Bool)
    (odd : Bool) (h : SatBy a (parityCNF edges odd)) : edgeXor edges a = odd := by
  induction edges generalizing odd with
  | nil =>
    cases odd
    · rfl
    · obtain ⟨l, mem, _⟩ := h [] (by simp [parityCNF])
      simp at mem
  | cons e es ih =>
    have tail (b : Bool) (opposite : a e ≠ b) :
        SatBy a (parityCNF es (if b then odd else !odd)) := by
      intro c hc
      have mem : (e, b) :: c ∈ parityCNF (e :: es) odd := by
        cases b
        · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))
        · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
      obtain ⟨l, inside, sat⟩ := h _ mem
      rcases List.mem_cons.mp inside with rfl | inside
      · exact False.elim (opposite sat)
      · exact ⟨l, inside, sat⟩
    change xor (a e) (edgeXor es a) = odd
    cases bit : a e
    · have t := ih odd (by simpa using tail true (by simp [bit]))
      rw [t]
      cases odd <;> rfl
    · have t := ih (!odd) (by simpa using tail false (by simp [bit]))
      rw [t]
      cases odd <;> rfl

private theorem edgeXorIncident (es : List (Edge Nat)) (a : Edge Nat → Bool) (v : Nat) :
    edgeXor (es.filter fun e => hit e v) a = parity (es.map fun e => (e, a e)) v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : hit e v <;>
      simp [h, edgeXor, parity, List.map_map, Function.comp_def] at ih ⊢ <;>
      rw [ih] <;> simp

def formula (vertices : List Nat) (edges : List (Edge Nat)) (charge : Nat → Bool) : FruchtCNF :=
  vertices.flatMap fun v => parityCNF (edges.filter fun e => hit e v) (charge v)

private theorem parityCNFWidth (edges : List (Edge Nat)) (odd : Bool)
    {c : List FruchtLit} (hc : c ∈ parityCNF edges odd) : c.length = edges.length := by
  induction edges generalizing odd c with
  | nil =>
    cases odd <;> simp [parityCNF] at hc <;> simp_all
  | cons e es ih =>
    rcases List.mem_append.mp hc with small | small
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp small
      simp [ih odd hd]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp small
      simp [ih (!odd) hd]

theorem cubicWidth (vertices : List Nat) (edges : List (Edge Nat)) (charge : Nat → Bool)
    (degree : ∀ v ∈ vertices, (edges.filter fun e => hit e v).length = 3)
    {c : List FruchtLit} (hc : c ∈ formula vertices edges charge) : c.length = 3 := by
  obtain ⟨v, member, clause⟩ := List.mem_flatMap.mp hc
  exact (parityCNFWidth _ _ clause).trans (degree v member)

private theorem xorSumZero {V : Type} (vs : List V) :
    xorSum vs (fun _ => false) = false := by
  induction vs <;> simp_all [xorSum]

private theorem xorSumXor {V : Type} (vs : List V) (a b : V → Bool) :
    xorSum vs (fun v => xor (a v) (b v)) = xor (xorSum vs a) (xorSum vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change xor (xor (a v) (b v)) (xorSum vs fun w => xor (a w) (b w)) =
      xor (xor (a v) (xorSum vs a)) (xor (b v) (xorSum vs b))
    rw [ih]
    have commute (p q r s : Bool) : xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by
      cases p <;> cases q <;> cases r <;> cases s <;> rfl
    exact commute _ _ _ _

private theorem xorIndicator (vs : List Nat) (v : Nat) (unique : vs.Nodup) :
    xorSum vs (fun u => decide (v = u)) = decide (v ∈ vs) := by
  induction vs with
  | nil => rfl
  | cons u vs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    change xor (decide (v = u)) (xorSum vs fun w => decide (v = w)) = _
    rw [ih tail]
    by_cases eq : v = u
    · subst u
      simp [fresh]
    · simp [eq]

private theorem totalParityZero (vertices : List Nat) (unique : vertices.Nodup)
    (edges : List (Edge Nat)) (a : Edge Nat → Bool)
    (covered : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices) :
    xorSum vertices (parity (edges.map fun e => (e, a e))) = false := by
  induction edges with
  | nil => exact xorSumZero vertices
  | cons e es ih =>
    obtain ⟨left, right⟩ := covered e List.mem_cons_self
    change xorSum vertices (fun v =>
      xor (a e && hit e v) (parity (es.map fun f => (f, a f)) v)) = false
    rw [xorSumXor, ih (fun f hf => covered f (List.mem_cons_of_mem _ hf))]
    cases bit : a e
    · simpa [bit] using xorSumZero vertices
    · simp only [Bool.true_and, hit, xorSumXor, xorIndicator _ _ unique, left, right]
      rfl

theorem oddUnsat (vertices : List Nat) (edges : List (Edge Nat)) (charge : Nat → Bool)
    (unique : vertices.Nodup) (covered : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices)
    (odd : xorSum vertices charge = true) (a : Edge Nat → Bool) :
    ¬ SatBy a (formula vertices edges charge) := by
  intro sat
  have atVertex (v : Nat) (hv : v ∈ vertices) :
      parity (edges.map fun e => (e, a e)) v = charge v := by
    rw [← edgeXorIncident]
    exact parityCNFSound _ a _ (fun c hc =>
      sat c (List.mem_flatMap.mpr ⟨v, hv, hc⟩))
  have total := totalParityZero vertices unique edges a covered
  unfold xorSum at total odd
  rw [List.map_congr_left atVertex] at total
  simp_all

def fixture : FruchtCNF := SatTseitinGirth.fixtureEncode SatTseitinGirth.fixtureEdges

theorem fixtureUnsat (a : Edge Nat → Bool) : ¬ SatBy a fixture := by
  apply oddUnsat (List.range 32) SatTseitinGirth.fixtureEdges (fun v => v == 0)
  · decide
  · decide
  · decide

theorem fixtureWidth : fixture.all (fun c => c.length == 3) = true := by decide

theorem fixtureCollision (b : Bool) :
    SatTseitinGirth.fixtureHistory b = some SatTseitinGirth.fixtureResidual :=
  SatTseitinGirth.fixtureCNFCollision b

def quotientEdges {V W : Type} (bucket : V → W) (es : List (Edge V)) : List (Edge W) :=
  es.map fun e => (bucket e.1, bucket e.2)

private theorem collapseZip {V W : Type} (bucket : V → W) (es : List (Edge V))
    (bits : List Bool) :
    collapseAssigned bucket (es.zip bits) = (quotientEdges bucket es).zip bits := by
  induction es generalizing bits with
  | nil => rfl
  | cons e es ih =>
    cases bits with
    | nil => rfl
    | cons bit bits => simp [collapseAssigned, quotientEdges] at ih ⊢; exact ih bits

private theorem collapseAppend {V W : Type} (bucket : V → W)
    (xs ys : List (Edge V × Bool)) :
    collapseAssigned bucket (xs ++ ys) =
      collapseAssigned bucket xs ++ collapseAssigned bucket ys := by
  simp [collapseAssigned]

/-- Keep singleton buckets for vertices we can observe and one bucket
for each detached even component. At fixed alignment, equality of
their charge totals is enough to recover all selected pivot bits. -/
theorem contractedFiberBound {V W : Type} [DecidableEq V] [DecidableEq W]
    (bucket : V → W) (members : W → List V)
    (unique : ∀ w, (members w).Nodup)
    (membership : ∀ v w, v ∈ members w ↔ bucket v = w)
    {keep : W → Prop} {selected other : List (Edge V)}
    (pivots : RetainedPivots keep (quotientEdges bucket selected)) (charge : V → Bool)
    (target : W → Bool)
    (histories : List (Choices (quotientEdges bucket selected).length
      (quotientEdges bucket other).length))
    (distinct : histories.Nodup)
    (totals : ∀ h ∈ histories, ∀ w, keep w →
      xorSum (members w)
        (chargeAfter charge (selected.zip (List.ofFn h.1) ++ other.zip (List.ofFn h.2))) = target w) :
    histories.length ≤ 2 ^ other.length := by
  have bound := alignedFiberBound (retainedPivots_independent pivots)
    (fun w => xorSum (members w) charge) target histories distinct ?_
  · simpa [quotientEdges] using bound
  · intro h inList w hw
    have expected := totals h inList w hw
    rw [collapsedCharge bucket members unique membership] at expected
    simpa [chargeFor, collapseAppend, collapseZip] using expected


end OddTseitinCore

#print axioms OddTseitinCore.oddUnsat
#print axioms OddTseitinCore.fixtureUnsat
#print axioms OddTseitinCore.fixtureWidth
#print axioms OddTseitinCore.fixtureCollision
#print axioms OddTseitinCore.contractedFiberBound

#print axioms OddTseitinCore.cubicWidth
