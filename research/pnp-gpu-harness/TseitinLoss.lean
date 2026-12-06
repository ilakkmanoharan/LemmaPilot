import TseitinForest

namespace TseitinLoss

open TseitinForest

def projected {n m : Nat} (f : Fin n → Fin m) (es : Edges n) : Edges m :=
  es.map fun e => (f e.1, f e.2)

private theorem mapConnection {n m : Nat} (f : Fin n → Fin m) {es : Edges n}
    {v w : Fin n} (h : ConnectedBy es v w) : ConnectedBy (projected f es) (f v) (f w) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (List.mem_map.mpr ⟨_, h, rfl⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

/-- Collapsing buckets can merge connected components, but a surjective
contraction cannot create a new component. Parallel edges and loops are
preserved as occurrences in the edge list. -/
theorem projectionComponents {n m : Nat} (f : Fin n → Fin m)
    (onto : ∀ x, ∃ v, f v = x) {es : Edges n}
    (old : Forest es) (new : Forest (projected f es)) :
    new.reps.length ≤ old.reps.length := by
  classical
  let pre := fun x => Classical.choose (onto x)
  have preimage (x : Fin m) : f (pre x) = x := Classical.choose_spec (onto x)
  let name := fun x => old.label (pre x)
  have unique : (new.reps.map name).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp new.unique)
    intro a b ha hb different same
    apply different
    have oldPath := old.components.mpr same
    have newPath := mapConnection f oldPath
    rw [preimage a, preimage b] at newPath
    exact (new.fixed a ha).symm.trans ((new.components.mp newPath).trans (new.fixed b hb))
  have included : new.reps.map name ⊆ old.reps := by
    intro v h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact old.represented (pre x)
  simpa using unique.length_le_of_subset included

/-- The exact nullity change is the number of merged vertices minus
the number of lost connected components. Express it additively to
avoid truncated subtraction on the right. -/
theorem nullityBalance {n m : Nat} (f : Fin n → Fin m) {es : Edges n}
    (old : Forest es) (new : Forest (projected f es)) :
    new.other.length + m + old.reps.length =
      old.other.length + n + new.reps.length := by
  have sourceTotal := old.partition.length_eq
  have targetTotal := new.partition.length_eq
  have sourceRank := old.rank
  have targetRank := new.rank
  simp only [List.length_append, projected, List.length_map] at sourceTotal targetTotal
  omega

theorem contractionNullityBound {n m : Nat} (f : Fin n → Fin m)
    (onto : ∀ x, ∃ v, f v = x) {es : Edges n}
    (old : Forest es) (new : Forest (projected f es)) :
    new.other.length ≤ old.other.length + (n - m) := by
  have balance := nullityBalance f old new
  have components := projectionComponents f onto old new
  omega

/-- If the full vertex set is partitioned into retained singleton
buckets and d detached buckets, only v-d identifications are charged. -/
theorem detachedNullityBound {n m v d : Nat} (f : Fin n → Fin m)
    (onto : ∀ x, ∃ w, f w = x) {es : Edges n}
    (old : Forest es) (new : Forest (projected f es))
    (vertices : n - v + d = m) (detached : d ≤ v) (bounded : v ≤ n) :
    new.other.length ≤ old.other.length + (v - d) := by
  have cap := contractionNullityBound f onto old new
  omega

private theorem liftContractionPath {n m : Nat} (f : Fin n → Fin m)
    (onto : ∀ x, ∃ v, f v = x) {es extra : Edges n}
    (fiber : ∀ v w, f v = f w → ConnectedBy extra v w)
    {x y : Fin m} (path : ConnectedBy (projected f es) x y) :
    ∀ v w, f v = x → f w = y → ConnectedBy (es ++ extra) v w := by
  have extraPath {v w : Fin n} (eq : f v = f w) : ConnectedBy (es ++ extra) v w :=
    (fiber v w eq).lift (fun _ h => List.mem_append.mpr (.inr h))
  induction path with
  | refl x => exact fun v w hv hw => extraPath (hv.trans hw.symm)
  | edge h =>
    obtain ⟨e, member, rfl⟩ := List.mem_map.mp h
    intro v w hv hw
    exact (extraPath hv).trans ((ConnectedBy.edge
      (List.mem_append.mpr (.inl member))).trans (extraPath hw.symm))
  | symm _ ih =>
    intro v w hv hw
    exact (ih w v hw hv).symm
  | @trans x y z _ _ first second =>
    intro v w hv hw
    obtain ⟨mid, midEq⟩ := onto y
    exact (first v mid hv midEq).trans (second mid w midEq hw)

private theorem mapAugmentedPath {n m : Nat} (f : Fin n → Fin m) {es extra : Edges n}
    (inside : ∀ e ∈ extra, f e.1 = f e.2) {v w : Fin n}
    (path : ConnectedBy (es ++ extra) v w) : ConnectedBy (projected f es) (f v) (f w) := by
  induction path with
  | refl => exact .refl _
  | @edge e h =>
    rcases List.mem_append.mp h with old | added
    · exact .edge (List.mem_map.mpr ⟨e, old, rfl⟩)
    · rw [inside e added]
      exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ first second => exact .trans first second

/-- A spanning tree inside each bucket can be charged as extra edges in
the original graph, instead of charging every identification as lost
rank. The resulting augmented subgraph has exactly the same nullity
as the contracted deleted-edge graph. -/
theorem nullityViaBucketTrees {n m : Nat} (f : Fin n → Fin m)
    (onto : ∀ x, ∃ v, f v = x) {es extra : Edges n}
    (inside : ∀ e ∈ extra, f e.1 = f e.2)
    (fiber : ∀ v w, f v = f w → ConnectedBy extra v w)
    (treeSize : m + extra.length = n)
    (augmented : Forest (es ++ extra)) (contracted : Forest (projected f es)) :
    augmented.other.length = contracted.other.length := by
  classical
  have same (v w : Fin n) :
      augmented.label v = augmented.label w ↔ contracted.label (f v) = contracted.label (f w) := by
    constructor
    · intro eq
      exact contracted.components.mp (mapAugmentedPath f inside (augmented.components.mpr eq))
    · intro eq
      exact augmented.components.mp
        (liftContractionPath f onto fiber (contracted.components.mpr eq) v w rfl rfl)
  let dest := fun v => contracted.label (f v)
  let preimage := fun x => Classical.choose (onto x)
  have pre (x : Fin m) : f (preimage x) = x := Classical.choose_spec (onto x)
  let source := fun x => augmented.label (preimage x)
  have forward : (augmented.reps.map dest).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp augmented.unique)
    intro a b ha hb ne eq
    exact ne ((augmented.fixed a ha).symm.trans
      (((same a b).mpr eq).trans (augmented.fixed b hb)))
  have back : (contracted.reps.map source).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp contracted.unique)
    intro a b ha hb ne eq
    have h := (same (preimage a) (preimage b)).mp eq
    rw [pre, pre] at h
    exact ne ((contracted.fixed a ha).symm.trans (h.trans (contracted.fixed b hb)))
  have forwardCover : augmented.reps.map dest ⊆ contracted.reps := by
    intro x h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact contracted.represented (f v)
  have backCover : contracted.reps.map source ⊆ augmented.reps := by
    intro x h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact augmented.represented (preimage v)
  have fwd := forward.length_le_of_subset forwardCover
  have bwd := back.length_le_of_subset backCover
  have a := augmented.partition.length_eq
  have b := contracted.partition.length_eq
  have ar := augmented.rank
  have br := contracted.rank
  simp only [List.length_append, List.length_map, projected] at fwd bwd a b
  omega

/-- An alignment cap and bounds on deleted-graph nullity and
identifications suffice to leave a specified cache exponent. -/
theorem keysFromContractionLoss {k a q₀ lost slack : Nat}
    (run : SatTseitinExpansion.HistoryPrefix k)
    (margin : slack + a + q₀ + lost ≤ run.minForks)
    (keys : List (List Nat)) (cover : run.leaves ≤ (keys.map List.sum).sum)
    (alignments : ∀ sizes ∈ keys, sizes.length ≤ 2 ^ a)
    (fibers : ∀ sizes ∈ keys, ∀ size ∈ sizes, size ≤ 2 ^ (q₀ + lost)) :
    2 ^ slack ≤ keys.length := by
  have combined := keysFromForestFibers (q := q₀ + lost) run (by omega)
    keys cover alignments fibers
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) combined

/-- Counting both the bridge loss and the whole nullity need not
lose the bridge pivots again. With k total deletions, b forks and
g bridges satisfy b+g=k. Forest rank r and nullity q satisfy r+q=k.
Consequently the surviving exponent can be measured directly in rank. -/
theorem rankMargin {k b g r q a : Nat} (history : b + g = k) (forest : r + q = k) :
    b - (a + q) = r - (a + g) := by
  omega

theorem keysFromRankMargin {k g r a slack : Nat}
    (run : SatTseitinExpansion.HistoryPrefix k)
    (bridges : run.minForks + g = k) (rank : slack + a + g ≤ r) (rBound : r ≤ k)
    (keys : List (List Nat)) (cover : run.leaves ≤ (keys.map List.sum).sum)
    (alignments : ∀ sizes ∈ keys, sizes.length ≤ 2 ^ a)
    (fibers : ∀ sizes ∈ keys, ∀ size ∈ sizes, size ≤ 2 ^ (k - r)) :
    2 ^ slack ≤ keys.length := by
  have lower := keysFromForestFibers (q := k - r) run (by omega)
    keys cover alignments fibers
  rw [rankMargin bridges (Nat.add_sub_of_le rBound)] at lower
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) lower


end TseitinLoss

#print axioms TseitinLoss.projectionComponents
#print axioms TseitinLoss.nullityBalance
#print axioms TseitinLoss.contractionNullityBound
#print axioms TseitinLoss.detachedNullityBound
#print axioms TseitinLoss.keysFromContractionLoss

#print axioms TseitinLoss.nullityViaBucketTrees

#print axioms TseitinLoss.rankMargin
#print axioms TseitinLoss.keysFromRankMargin
