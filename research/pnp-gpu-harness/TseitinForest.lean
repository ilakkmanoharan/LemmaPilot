import SatTseitinFibers

namespace TseitinForest

open SatTseitinCache SatTseitinFibers

abbrev Edges (n : Nat) := List (Edge (Fin n))

/-- Each new forest edge admits a cut crossed by it and by no
previously chosen edge (the list is in reverse insertion order). -/
inductive CutOrder {n : Nat} : Edges n → Prop where
  | nil : CutOrder []
  | cons {e : Edge (Fin n)} {es : Edges n} (cut : Fin n → Bool)
      (cross : xor (cut e.1) (cut e.2) = true)
      (inside : ∀ f ∈ es, cut f.1 = cut f.2)
      (tail : CutOrder es) : CutOrder (e :: es)

private theorem parityZeroOnBucket {n : Nat} (cut : Fin n → Bool)
    (es : Edges n) (inside : ∀ e ∈ es, cut e.1 = cut e.2) :
    parity (collapseAssigned cut (allBits es true)) true = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change xor (true && hit (cut e.1, cut e.2) true)
      (parity (collapseAssigned cut (allBits es true)) true) = false
    rw [ih (fun f hf => inside f (List.mem_cons_of_mem _ hf))]
    simp [hit, inside e List.mem_cons_self]

private theorem xorSumFalseOf {V : Type} (vs : List V) (a : V → Bool)
    (zero : ∀ v ∈ vs, a v = false) : xorSum vs a = false := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change xor (a v) (xorSum vs a) = false
    rw [zero v List.mem_cons_self, ih (fun w hw => zero w (List.mem_cons_of_mem _ hw))]
    rfl

theorem cutOrderIndependent {n : Nat} {es : Edges n} (order : CutOrder es) :
    IndependentOn (fun _ => True) es := by
  induction order with
  | nil =>
    intro sub h nonempty
    cases h
    exact False.elim (nonempty rfl)
  | @cons e es cut cross inside tail ih =>
    intro support sub nonempty
    cases sub with
    | cons _ h => exact ih _ h nonempty
    | @cons_cons remaining _ _ h =>
      let members := fun b => (List.finRange n).filter (fun v => cut v == b)
      have unique (b : Bool) : (members b).Nodup :=
        List.filter_sublist.nodup (List.nodup_finRange n)
      have mem (v : Fin n) (b : Bool) : v ∈ members b ↔ cut v = b := by
        simp [members]
      apply Classical.byContradiction
      intro noWitness
      have zero (v : Fin n) : parity (allBits (e :: remaining) true) v = false := by
        cases eq : parity (allBits (e :: remaining) true) v
        · rfl
        · exact False.elim (noWitness ⟨v, trivial, eq⟩)
      have collapse := collapsedCharge cut members unique mem (fun _ => false)
        (allBits (e :: remaining) true) true
      have head : hit (cut e.1, cut e.2) true = true := by
        cases h₁ : cut e.1 <;> cases h₂ : cut e.2 <;> simp_all [hit]
      have rest := parityZeroOnBucket cut remaining (fun f hf => inside f (h.subset hf))
      have zeroCharge : chargeAfter (fun _ : Fin n => false) (allBits (e :: remaining) true) =
          parity (allBits (e :: remaining) true) := by
        funext v
        simp [chargeAfter]
      rw [zeroCharge] at collapse
      rw [xorSumFalseOf _ _ (fun v _ => zero v)] at collapse
      change false = xor (xorSum (members true) (fun _ => false))
        (xor (true && hit (cut e.1, cut e.2) true)
          (parity (collapseAssigned cut (allBits remaining true)) true)) at collapse
      rw [xorSumFalseOf _ _ (fun _ _ => rfl), head, rest] at collapse
      contradiction

inductive ConnectedBy {n : Nat} (edges : Edges n) : Fin n → Fin n → Prop where
  | refl (v) : ConnectedBy edges v v
  | edge {e} : e ∈ edges → ConnectedBy edges e.1 e.2
  | symm {v w} : ConnectedBy edges v w → ConnectedBy edges w v
  | trans {u v w} : ConnectedBy edges u v → ConnectedBy edges v w → ConnectedBy edges u w

private theorem ConnectedBy.lift {n : Nat} {a b : Edges n} (subset : a ⊆ b)
    {v w : Fin n} (path : ConnectedBy a v w) : ConnectedBy b v w := by
  induction path with
  | refl => exact .refl _
  | edge h => exact .edge (subset h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

structure Forest {n : Nat} (edges : Edges n) where
  chosen : Edges n
  other : Edges n
  label : Fin n → Fin n
  reps : List (Fin n)
  partition : (chosen ++ other).Perm edges
  cuts : CutOrder chosen
  closed : ∀ e ∈ edges, label e.1 = label e.2
  connected : ∀ v, ConnectedBy chosen v (label v)
  represented : ∀ v, label v ∈ reps
  fixed : ∀ v ∈ reps, label v = v
  unique : reps.Nodup
  rank : reps.length + chosen.length = n

/-- Greedy union of classes chooses a spanning forest and records one
cut for every merge. No connectivity or expansion hypothesis is needed. -/
noncomputable def spanningForest {n : Nat} (edges : Edges n) : Forest edges := by
  induction edges with
  | nil =>
    exact ⟨[], [], id, List.finRange n, .nil, .nil, by simp, .refl,
      List.mem_finRange, by simp, List.nodup_finRange n, by simp⟩
  | cons e es ih =>
    by_cases same : ih.label e.1 = ih.label e.2
    · exact { ih with
        other := e :: ih.other
        partition := List.perm_middle.trans (ih.partition.cons e)
        closed := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact same
          · exact ih.closed f hf }
    · let a := ih.label e.1
      let b := ih.label e.2
      let merge : Fin n → Fin n := fun v => if v = b then a else v
      have distinct : a ≠ b := same
      have sel (f : Edge (Fin n)) (hf : f ∈ ih.chosen) : f ∈ es :=
        ih.partition.mem_iff.mp (List.mem_append.mpr (.inl hf))
      have before (v : Fin n) : ConnectedBy (e :: ih.chosen) v (ih.label v) :=
        (ih.connected v).lift (fun _ hv => List.mem_cons_of_mem _ hv)
      refine ⟨e :: ih.chosen, ih.other, merge ∘ ih.label, ih.reps.erase b,
        ih.partition.cons e, ?_, ?_, ?_, ?_, ?_,
        List.erase_sublist.nodup ih.unique, ?_⟩
      · refine .cons (fun v => ih.label v == a) ?_ ?_ ih.cuts
        · simp [a, Ne.symm same]
        · intro f hf
          rw [ih.closed f (sel f hf)]
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp [merge, a, b, same]
        · exact congrArg merge (ih.closed f hf)
      · intro v
        by_cases eq : ih.label v = b
        · have path : ConnectedBy (e :: ih.chosen) v a := by
            have toEndpoint : ConnectedBy (e :: ih.chosen) (ih.label v) e.2 := by
              rw [eq]
              exact (before e.2).symm
            exact (before v).trans (toEndpoint.trans
              ((ConnectedBy.edge List.mem_cons_self).symm.trans (before e.1)))
          simpa [merge, eq] using path
        · simpa [merge, eq] using before v
      · intro v
        by_cases eq : ih.label v = b
        · simp [merge, eq, List.mem_erase_of_ne distinct, a, ih.represented]
        · simp [merge, eq, List.mem_erase_of_ne eq, ih.represented]
      · intro v hv
        have h := ih.unique.mem_erase_iff.mp hv
        simp [merge, ih.fixed v h.2, h.1]
      · have removed : b ∈ ih.reps := ih.represented e.2
        have pos := List.length_pos_of_mem removed
        simp only [List.length_erase_of_mem removed, List.length_cons]
        have rank := ih.rank
        omega

theorem Forest.components {n : Nat} {es : Edges n} (forest : Forest es)
    {v w : Fin n} : ConnectedBy es v w ↔ forest.label v = forest.label w := by
  constructor
  · intro path
    induction path with
    | refl => rfl
    | edge member => exact forest.closed _ member
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
  · intro eq
    have selected : ConnectedBy forest.chosen v w :=
      (forest.connected v).trans (by rw [eq]; exact (forest.connected w).symm)
    exact selected.lift (fun _ h => forest.partition.mem_iff.mp (List.mem_append.mpr (.inl h)))

theorem Forest.rankByEdges {n : Nat} {es : Edges n} (forest : Forest es) :
    forest.chosen.length = n - forest.reps.length ∧
    forest.other.length = es.length - forest.chosen.length := by
  have rank := forest.rank
  have total := forest.partition.length_eq
  simp only [List.length_append] at total
  constructor <;> omega

/-- The worst assignment fiber of one fixed alignment, when all
contracted bucket totals are fixed. A spanning forest determines
n - c bits, where c is the number of components. -/
theorem forestFiberBound {n : Nat} {es : Edges n} (forest : Forest es)
    (charge target : Fin n → Bool)
    (histories : List (Choices forest.chosen.length forest.other.length))
    (unique : histories.Nodup)
    (known : ∀ h ∈ histories, ∀ v, chargeFor forest.chosen forest.other charge h v = target v) :
    histories.length ≤ 2 ^ (es.length - (n - forest.reps.length)) := by
  rw [← forest.rankByEdges.1, ← forest.rankByEdges.2]
  exact alignedFiberBound (cutOrderIndependent forest.cuts) charge target histories unique
    (fun h hh v _ => known h hh v)

/-- A vertex alignment matches the residual edges and Boolean charges. -/
structure Aligns {V W : Type} (src : V → V → Prop) (dst : W → W → Prop)
    (srcCharge : V → Bool) (dstCharge : W → Bool) (f : V → W) : Prop where
  invertible : ∃ inv : W → V, (∀ v, inv (f v) = v) ∧ (∀ w, f (inv w) = w)
  edges : ∀ v w, src v w ↔ dst (f v) (f w)
  charge : ∀ v, srcCharge v = dstCharge (f v)

def Rigid {V : Type} (edge : V → V → Prop) (charge : V → Bool) : Prop :=
  ∀ f, Aligns edge edge charge charge f → ∀ v, f v = v

/-- With a fixed labelled residual, ambiguity is controlled by its own
charge-preserving automorphisms, not by the initial graph's symmetry. -/
theorem relativeAlignment {V W : Type} {src : V → V → Prop} {dst : W → W → Prop}
    {sc : V → Bool} {dc : W → Bool} {f g : V → W}
    (first : Aligns src dst sc dc f) (second : Aligns src dst sc dc g)
    (inv : W → V) (left : ∀ v, inv (f v) = v) (right : ∀ w, f (inv w) = w) :
    Aligns src src sc sc (inv ∘ g) := by
  obtain ⟨back, bl, br⟩ := second.invertible
  refine ⟨⟨back ∘ f, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    simp [right, bl]
  · intro v
    simp [br, left]
  · intro v w
    exact (second.edges v w).trans (by
      simpa [Function.comp_def, right] using (first.edges (inv (g v)) (inv (g w))).symm)
  · intro v
    exact (second.charge v).trans (by
      simpa [Function.comp_def, right] using (first.charge (inv (g v))).symm)

theorem uniqueRigidAlignment {V W : Type} {src : V → V → Prop} {dst : W → W → Prop}
    {sc : V → Bool} {dc : W → Bool} {f g : V → W}
    (rigid : Rigid src sc) (first : Aligns src dst sc dc f) (second : Aligns src dst sc dc g) :
    f = g := by
  obtain ⟨inv, left, right⟩ := first.invertible
  funext v
  have eq := congrArg f (rigid _ (relativeAlignment first second inv left right) v)
  simpa [Function.comp_def, right] using eq.symm

/-- One fixed labelled residual has at most as many alignments to
a given key as charge-preserving automorphisms of that residual. -/
theorem fixedAlignmentCount {V W : Type} {src : V → V → Prop} {dst : W → W → Prop}
    {sc : V → Bool} {dc : W → Bool} {ref : V → W}
    (first : Aligns src dst sc dc ref)
    (automorphisms : List (V → V))
    (cover : ∀ f, Aligns src src sc sc f → f ∈ automorphisms)
    (alignments : List (V → W)) (unique : alignments.Nodup)
    (valid : ∀ f ∈ alignments, Aligns src dst sc dc f) :
    alignments.length ≤ automorphisms.length := by
  obtain ⟨inv, left, right⟩ := first.invertible
  let rel := fun f : V → W => inv ∘ f
  have distinct : (alignments.map rel).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp unique).imp
    intro a b ne eq
    apply ne
    funext v
    have same := congrArg ref (congrFun eq v)
    simpa [rel, Function.comp_def, right] using same
  have subset : alignments.map rel ⊆ automorphisms := by
    intro f member
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
    exact cover _ (relativeAlignment first (valid g hg) inv left right)
  simpa using distinct.length_le_of_subset subset

/-- If the residual associated with each pattern is rigid, a renamed
key has at most one alignment per admissible labelled pattern. -/
theorem rigidAlignmentCount {P V W : Type} (patterns : List P)
    (src : P → V → V → Prop) (dst : W → W → Prop)
    (sc : P → V → Bool) (dc : W → Bool)
    (records : List (P × (V → W))) (unique : records.Nodup)
    (valid : ∀ pair ∈ records, pair.1 ∈ patterns ∧
      Rigid (src pair.1) (sc pair.1) ∧ Aligns (src pair.1) dst (sc pair.1) dc pair.2) :
    records.length ≤ patterns.length := by
  have injective : (records.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp unique)
    intro a b ha hb different same
    obtain ⟨p, f⟩ := a
    obtain ⟨q, g⟩ := b
    change p = q at same
    subst q
    exact different (Prod.ext rfl
      (uniqueRigidAlignment (valid (p, f) ha).2.1 (valid (p, f) ha).2.2 (valid (p, g) hb).2.2))
  have covered : records.map Prod.fst ⊆ patterns := by
    intro p member
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp member
    exact (valid pair hp).1
  simpa using injective.length_le_of_subset covered


/-- With h fork bits guaranteed and a + q bits lost to alignment
and forest fibers, the remaining exponent is h - (a + q). -/
theorem keysFromForestFibers {k a q : Nat} (run : SatTseitinExpansion.HistoryPrefix k)
    (loss : a + q ≤ run.minForks)
    (keys : List (List Nat)) (cover : run.leaves ≤ (keys.map List.sum).sum)
    (alignments : ∀ sizes ∈ keys, sizes.length ≤ 2 ^ a)
    (nullity : ∀ sizes ∈ keys, ∀ size ∈ sizes, size ≤ 2 ^ q) :
    2 ^ (run.minForks - (a + q)) ≤ keys.length := by
  have supports : ∀ sizes ∈ keys, sizes.sum ≤ 2 ^ (a + q) :=
    fun sizes mem => canonicalFiberBound sizes (alignments sizes mem) (nullity sizes mem)
  have capped (xs : List (List Nat)) (bound : ∀ sizes ∈ xs, sizes.sum ≤ 2 ^ (a + q)) :
      (xs.map List.sum).sum ≤ xs.length * 2 ^ (a + q) := by
    induction xs with
    | nil => simp
    | cons head rest ih =>
      have headCap := bound head List.mem_cons_self
      have tailCap := ih (fun sizes mem => bound sizes (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have h := Nat.le_trans run.leavesLower (Nat.le_trans cover (capped keys supports))
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (a + q)) _ (Nat.pow_pos (by decide : 0 < 2))
  rw [← Nat.pow_add, Nat.sub_add_cancel loss]
  exact h


end TseitinForest

#print axioms TseitinForest.cutOrderIndependent
#print axioms TseitinForest.spanningForest
#print axioms TseitinForest.forestFiberBound

#print axioms TseitinForest.rigidAlignmentCount

#print axioms TseitinForest.fixedAlignmentCount

#print axioms TseitinForest.Forest.components

#print axioms TseitinForest.keysFromForestFibers
