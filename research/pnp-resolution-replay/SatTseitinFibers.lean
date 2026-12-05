import SatTseitinExpansion

namespace SatTseitinFibers

open SatTseitinCache SatTseitinGirth

/-- Every nonempty disagreement among the selected edges changes
at least one of the retained vertex charges. -/
def IndependentOn {V : Type} [DecidableEq V] (keep : V → Prop)
    (selected : List (Edge V)) : Prop :=
  ∀ support, support.Sublist selected → support ≠ [] →
    ∃ v, keep v ∧ parity (allBits support true) v = true

/-- A leaf pivot, with the additional requirement that the distinguishing
vertex survives the component projection. -/
inductive RetainedPivots {V : Type} [DecidableEq V] (keep : V → Prop) :
    List (Edge V) → Prop where
  | nil : RetainedPivots keep []
  | cons {edge rest} (v : V) (retained : keep v) (incident : hit edge v = true)
      (absent : ∀ e ∈ rest, hit e v = false) (tail : RetainedPivots keep rest) :
      RetainedPivots keep (edge :: rest)

private theorem noHitParity {V : Type} [DecidableEq V] (edges : List (Edge V)) (v : V)
    (absent : ∀ e ∈ edges, hit e v = false) :
    parity (allBits edges true) v = false := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    change xor (hit e v) (parity (allBits rest true) v) = false
    rw [absent e (by simp), ih (fun f hf => absent f (by simp [hf]))]
    rfl

theorem retainedPivots_independent {V : Type} [DecidableEq V] {keep : V → Prop}
    {selected : List (Edge V)} (order : RetainedPivots keep selected) :
    IndependentOn keep selected := by
  induction order with
  | nil =>
    intro support inside nonempty
    cases inside
    exact False.elim (nonempty rfl)
  | @cons e rest v hv hitHead absent tail ih =>
    intro support inside nonempty
    cases inside with
    | cons _ sub => exact ih support sub nonempty
    | cons_cons _ sub =>
      refine ⟨v, hv, ?_⟩
      change xor (hit e v) (parity (allBits _ true) v) = true
      rw [hitHead, noHitParity _ v (fun f hf => absent f (sub.subset hf))]
      rfl

/-- Compare full residual histories after fixing labels of the retained
component. The histories agree outside the selected independent columns. -/
theorem recoverSelected {V : Type} [DecidableEq V] {keep : V → Prop}
    {selected : List (Edge V)} (independent : IndependentOn keep selected)
    {xs ys : List Bool} (hx : xs.length = selected.length)
    (hy : ys.length = selected.length) (charge : V → Bool)
    (other : List (Edge V × Bool))
    (same : ∀ v, keep v →
      chargeAfter charge (selected.zip xs ++ other) v =
        chargeAfter charge (selected.zip ys ++ other) v) :
    xs = ys := by
  by_cases agreement : disagreement selected xs ys = []
  · exact disagreement_empty hx hy agreement
  · obtain ⟨v, hv, nonzero⟩ :=
      independent _ (disagreement_sublist selected xs ys) agreement
    rw [disagreement_parity selected hx hy] at nonzero
    have eq := same v hv
    simp only [chargeAfter, parity_append] at eq
    cases h₁ : parity (selected.zip xs) v <;> cases h₂ : parity (selected.zip ys) v <;>
      cases h₃ : parity other v <;> cases h₄ : charge v <;> simp_all

abbrev Choices (k t : Nat) := (Fin k → Bool) × (Fin t → Bool)

def chargeFor {V : Type} [DecidableEq V] (selected other : List (Edge V))
    (charge : V → Bool) (bits : Choices selected.length other.length) : V → Bool :=
  chargeAfter charge
    (selected.zip (List.ofFn bits.1) ++ other.zip (List.ofFn bits.2))

private theorem assignmentsComplete {n : Nat} (f : Fin n → Bool) :
    f ∈ SatResolutionDag.GuardFamily.assignments n := by
  induction n with
  | zero =>
    have eq : f = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [SatResolutionDag.GuardFamily.assignments, eq]
  | succ n ih =>
    let tail : Fin n → Bool := fun i => f i.succ
    have eq : Fin.cases (f 0) tail = f := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [SatResolutionDag.GuardFamily.assignments]
    cases h : f 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, ih tail, by simpa [h] using eq⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, ih tail, by simpa [h] using eq⟩)

/-- One alignment class fixes the deleted edge list, the retained
vertices, and the labelled charge vector there. The unselected bits
determine the entire history within that class. -/
theorem alignedFiberBound {V : Type} [DecidableEq V] {keep : V → Prop}
    {selected other : List (Edge V)} (independent : IndependentOn keep selected)
    (charge target : V → Bool)
    (histories : List (Choices selected.length other.length)) (unique : histories.Nodup)
    (agreeTarget : ∀ h ∈ histories, ∀ v, keep v → chargeFor selected other charge h v = target v) :
    histories.length ≤ 2 ^ other.length := by
  have uniqueTail : (histories.map Prod.snd).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp unique)
    intro a b ha hb different sameTail
    apply different
    apply Prod.ext _ sameTail
    have sameWords := recoverSelected independent (by simp) (by simp) charge
      (other.zip (List.ofFn a.2)) (xs := List.ofFn a.1) (ys := List.ofFn b.1)
      (fun v hv => by simpa only [chargeFor, sameTail] using
        (agreeTarget a ha v hv).trans (agreeTarget b hb v hv).symm)
    funext i
    have indexEq := congrArg (fun bits : List Bool => bits[i.val]?) sameWords
    simpa using indexEq
  have cover : histories.map Prod.snd ⊆ SatResolutionDag.GuardFamily.assignments other.length := by
    intro bits _
    exact assignmentsComplete bits
  simpa only [List.length_map, SatResolutionDag.GuardFamily.assignments_length] using
    uniqueTail.length_le_of_subset cover

private theorem bucketSumBound (sizes : List Nat) (cap : Nat)
    (bounded : ∀ size ∈ sizes, size ≤ cap) : sizes.sum ≤ sizes.length * cap := by
  induction sizes with
  | nil => simp
  | cons size rest ih =>
    have head := bounded size (by simp)
    have tail := ih (fun t ht => bounded t (by simp [ht]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A canonical key can be covered by several aligned classes. If
there are at most 2^a classes, each with at most 2^q assignments,
the key accounts for at most 2^(a+q) distinct histories. -/
theorem canonicalFiberBound {a q : Nat} (sizes : List Nat) (classes : sizes.length ≤ 2 ^ a)
    (aligned : ∀ size ∈ sizes, size ≤ 2 ^ q) : sizes.sum ≤ 2 ^ (a + q) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (bucketSumBound sizes (2 ^ q) aligned) (Nat.mul_le_mul_right _ classes)

theorem keyCountFromAlignedCovers {k a q : Nat} (run : SatTseitinExpansion.HistoryPrefix k)
    (budget : k ≤ 3 * run.minForks) (loss : a + q ≤ k / 3)
    (keys : List (List Nat)) (cover : run.leaves ≤ (keys.map List.sum).sum)
    (classes : ∀ sizes ∈ keys, sizes.length ≤ 2 ^ a)
    (aligned : ∀ sizes ∈ keys, ∀ size ∈ sizes, size ≤ 2 ^ q) :
    2 ^ (k / 3 - (a + q)) ≤ keys.length := by
  have bounds : ∀ size ∈ keys.map List.sum, size ≤ 2 ^ (a + q) := by
    intro size hm
    obtain ⟨sizes, hs, rfl⟩ := List.mem_map.mp hm
    exact canonicalFiberBound sizes (classes sizes hs) (aligned sizes hs)
  simpa only [List.length_map] using
    SatTseitinExpansion.exponentAfterMerging run budget loss (keys.map List.sum) cover bounds

/-- Collapsing even detached components retains their total charges.
The sum of the vertex charges in a bucket is their XOR. -/
def xorSum {V : Type} (vertices : List V) (label : V → Bool) : Bool :=
  (vertices.map label).foldr xor false

private theorem xorSum_add {V : Type} (vs : List V) (a b : V → Bool) :
    xorSum vs (fun v => xor (a v) (b v)) = xor (xorSum vs a) (xorSum vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change xor (xor (a v) (b v)) (xorSum vs fun w => xor (a w) (b w)) =
      xor (xor (a v) (xorSum vs a)) (xor (b v) (xorSum vs b))
    rw [ih]
    have interchange (a b c d : Bool) :
        xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    exact interchange _ _ _ _

private theorem xorSum_zero {V : Type} (vs : List V) :
    xorSum vs (fun _ => false) = false := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    change xor false (xorSum rest (fun _ => false)) = false
    rw [ih]
    rfl

private theorem xorSum_single {V : Type} [DecidableEq V] (vs : List V) (v : V)
    (unique : vs.Nodup) : xorSum vs (fun x => decide (v = x)) = decide (v ∈ vs) := by
  induction vs with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    change xor (decide (v = first)) (xorSum rest fun x => decide (v = x)) = _
    rw [ih tail]
    by_cases eq : v = first
    · subst first
      simp [fresh]
    · simp [eq]

def collapseAssigned {V W : Type} (bucket : V → W) (fixed : List (Edge V × Bool)) :
    List (Edge W × Bool) :=
  fixed.map fun (e, bit) => ((bucket e.1, bucket e.2), bit)

/-- Charge totals commute with contraction. In particular a deleted
edge internal to one collapsed component has zero effect on its total. -/
theorem collapsedCharge {V W : Type} [DecidableEq V] [DecidableEq W]
    (bucket : V → W) (members : W → List V)
    (unique : ∀ w, (members w).Nodup)
    (membership : ∀ v w, v ∈ members w ↔ bucket v = w)
    (charge : V → Bool) (fixed : List (Edge V × Bool)) (w : W) :
    xorSum (members w) (chargeAfter charge fixed) =
      chargeAfter (fun x => xorSum (members x) charge) (collapseAssigned bucket fixed) w := by
  have contribution (e : Edge V) (bit : Bool) :
      xorSum (members w) (fun v => bit && hit e v) =
        (bit && hit (bucket e.1, bucket e.2) w) := by
    cases bit with
    | false =>
      change xorSum (members w) (fun _ => false) = false
      exact xorSum_zero _
    | true =>
      change xorSum (members w) (fun v => xor (decide (e.1 = v)) (decide (e.2 = v))) = _
      rw [xorSum_add, xorSum_single _ _ (unique w), xorSum_single _ _ (unique w)]
      simp [hit, membership]
  have total : xorSum (members w) (parity fixed) = parity (collapseAssigned bucket fixed) w := by
    induction fixed with
    | nil =>
      change xorSum (members w) (fun _ => false) = false
      exact xorSum_zero _
    | cons item rest ih =>
      change xorSum (members w)
        (fun v => xor (item.2 && hit item.1 v) (parity rest v)) =
        xor (item.2 && hit (bucket item.1.1, bucket item.1.2) w)
          (parity (collapseAssigned bucket rest) w)
      rw [xorSum_add, contribution, ih]
  exact (xorSum_add _ _ _).trans (by simp only [chargeAfter, total])

#print axioms retainedPivots_independent
#print axioms alignedFiberBound
#print axioms collapsedCharge
#print axioms keyCountFromAlignedCovers

end SatTseitinFibers
