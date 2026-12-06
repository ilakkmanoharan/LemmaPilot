import SatTseitinAlignment

namespace SatTseitinRobustAlignment

/-- A one-sided robust asymmetry constant is numerator / denominator:
every permutation loses at least this many edges per moved vertex. -/
theorem supportFromDefect {k hidden moved defect numerator denominator : Nat}
    (positive : 0 < numerator)
    (robust : numerator * moved ≤ denominator * defect)
    (lowDefect : defect ≤ k + hidden) :
    moved ≤ denominator * (k + hidden) / numerator := by
  rw [Nat.le_div_iff_mul_le positive, Nat.mul_comm moved]
  exact Nat.le_trans robust (Nat.mul_le_mul_left denominator lowDefect)

theorem supportFromResidual {V : Type} (graph : List (SatTseitinCache.Edge V))
    (inside : V → Bool) (deleted preserved : SatTseitinCache.Edge V → Bool)
    {k hidden moved numerator denominator : Nat} (positive : 0 < numerator)
    (robust : numerator * moved ≤
      denominator * (graph.filter (fun e => !preserved e)).length)
    (cut : ∀ e ∈ graph, inside e.1 ≠ inside e.2 → deleted e = true)
    (aligned : ∀ e ∈ graph,
      SatTseitinAlignment.visible inside deleted e = true → preserved e = true)
    (deletedBound : (graph.filter deleted).length ≤ k)
    (exteriorBound : (graph.filter (SatTseitinAlignment.exterior inside)).length ≤ hidden) :
    moved ≤ denominator * (k + hidden) / numerator := by
  apply supportFromDefect positive robust
  exact Nat.le_trans (SatTseitinAlignment.alignmentDefect graph inside deleted preserved cut aligned)
    (Nat.add_le_add deletedBound exteriorBound)

abbrev PartialLabel (V W : Type) := V → Option W

def writeLabel {V W : Type} [DecidableEq V] (f : PartialLabel V W)
    (v : V) (y : W) : PartialLabel V W :=
  fun w => if w = v then some y else f w

/-- An order of parent/child edges. Each parent lies outside the
currently unlabelled set, and its child is removed from that set. -/
inductive AnchoredOrder {V : Type} [DecidableEq V] (edge : V → V → Prop) :
    List V → List (V × V) → Prop where
  | nil : AnchoredOrder edge [] []
  | step {remaining rest parent child}
      (hc : child ∈ remaining) (hp : parent ∉ remaining) (link : edge parent child)
      (tail : AnchoredOrder edge (remaining.erase child) rest) :
      AnchoredOrder edge remaining ((parent, child) :: rest)

theorem anchoredLength {V : Type} [DecidableEq V] {edge : V → V → Prop}
    {remaining : List V} {order : List (V × V)} (certificate : AnchoredOrder edge remaining order) :
    order.length = remaining.length := by
  induction certificate with
  | nil => rfl
  | @step remaining rest parent child hc hp link tail ih =>
    rw [List.length_cons, ih, List.length_erase_of_mem hc]
    have nonzero := List.length_pos_of_mem hc
    omega

/-- Connectivity supplies this boundary condition for any nonempty
moved support with a fixed vertex outside it. -/
theorem anchoredOrderExists {V : Type} [DecidableEq V] (edge : V → V → Prop)
    (support : List V)
    (boundary : ∀ remaining, remaining.Sublist support → remaining ≠ [] →
      ∃ parent child, parent ∉ remaining ∧ child ∈ remaining ∧ edge parent child) :
    ∃ order, AnchoredOrder edge support order := by
  have helper (n : Nat) : ∀ remaining : List V, remaining.length = n →
      remaining.Sublist support → ∃ order, AnchoredOrder edge remaining order := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro remaining length sub
      by_cases empty : remaining = []
      · subst remaining
        exact ⟨[], .nil⟩
      · obtain ⟨parent, child, hp, hc, link⟩ := boundary remaining sub empty
        have shorter : (remaining.erase child).length < n := by
          rw [List.length_erase_of_mem hc]
          have positive := List.length_pos_of_mem hc
          omega
        obtain ⟨tail, order⟩ := ih _ shorter _ rfl (List.erase_sublist.trans sub)
        exact ⟨(parent, child) :: tail, .step hc hp link order⟩
  exact helper _ support rfl (List.Sublist.refl _)

/-- Enumerate label maps by choosing the image of each child from the
host neighbors of its already assigned parent. -/
def extensions {V W : Type} [DecidableEq V] (neighbors : W → List W) :
    List (V × V) → PartialLabel V W → List (PartialLabel V W)
  | [], current => [current]
  | (p, c) :: rest, current =>
    match current p with
    | none => []
    | some y => (neighbors y).flatMap fun z =>
      extensions neighbors rest (writeLabel current c z)

private theorem sumLengths {T : Type} (xs : List T) (f : T → Nat) (cap : Nat)
    (bound : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head := bound x (by simp)
    have tail := ih (fun z hz => bound z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem extensionsBound {V W : Type} [DecidableEq V] (neighbors : W → List W) (d : Nat)
    (degree : ∀ y, (neighbors y).length ≤ d)
    (order : List (V × V)) (seed : PartialLabel V W) :
    (extensions neighbors order seed).length ≤ d ^ order.length := by
  induction order generalizing seed with
  | nil => simp [extensions]
  | cons pair rest ih =>
    obtain ⟨p,c⟩ := pair
    cases value : seed p with
    | none => simp [extensions, value]
    | some y =>
      simp only [extensions, value, List.length_flatMap, List.length_cons, Nat.pow_succ]
      exact Nat.le_trans (sumLengths _ _ _ (fun z _ => ih (writeLabel seed c z)))
        (by rw [Nat.mul_comm (d ^ rest.length) d]; exact Nat.mul_le_mul_right _ (degree y))

/-- Every actual embedding compatible with the fixed labels occurs
among the neighbor-guided extensions. -/
theorem extensionsCover {V W : Type} [DecidableEq V]
    {edge : V → V → Prop} {remaining : List V} {order : List (V × V)}
    (certificate : AnchoredOrder edge remaining order) (neighbors : W → List W)
    (embedding : V → W) (preserve : ∀ p c, edge p c → embedding c ∈ neighbors (embedding p))
    (seed : PartialLabel V W) (unique : remaining.Nodup)
    (assigned : ∀ v, v ∉ remaining → seed v = some (embedding v)) :
    (fun v => some (embedding v)) ∈ extensions neighbors order seed := by
  induction certificate generalizing seed with
  | nil =>
    have eq : seed = fun v => some (embedding v) := funext fun v => assigned v (by simp)
    simp [extensions, eq]
  | @step remaining rest parent child hc hp link tail ih =>
    simp only [extensions, assigned parent hp, List.mem_flatMap]
    refine ⟨embedding child, preserve parent child link, ?_⟩
    apply ih _ (unique.erase child)
    intro v hv
    by_cases eq : v = child
    · simp [writeLabel, eq]
    · have prior : v ∉ remaining := by
        intro inside
        exact hv ((unique.mem_erase_iff).mpr ⟨eq, inside⟩)
      simp [writeLabel, eq, assigned v prior]

/-- A fixed support of j moved vertices contributes at most d^j
candidate residual embeddings. No choices for exterior extensions enter. -/
theorem fixedSupportBound {V W : Type} [DecidableEq V] {edge : V → V → Prop}
    {support : List V} {order : List (V × V)} (certificate : AnchoredOrder edge support order)
    (neighbors : W → List W) (d : Nat) (degree : ∀ y, (neighbors y).length ≤ d)
    (base : V → W) (alignments : List (V → W)) (distinct : alignments.Nodup)
    (supportUnique : support.Nodup)
    (fixed : ∀ emb ∈ alignments, ∀ v, v ∉ support → emb v = base v)
    (preserve : ∀ emb ∈ alignments, ∀ p c, edge p c → emb c ∈ neighbors (emb p)) :
    alignments.length ≤ d ^ support.length := by
  let seed : PartialLabel V W := fun v => if v ∈ support then none else some (base v)
  let encode : (V → W) → PartialLabel V W := fun emb v => some (emb v)
  have injective : Function.Injective encode := by
    intro a b eq
    funext v
    exact Option.some.inj (congrFun eq v)
  have nodup : (alignments.map encode).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp distinct).imp (fun h eq => h (injective eq))
  have cover : alignments.map encode ⊆ extensions neighbors order seed := by
    intro f hf
    obtain ⟨emb, mem, rfl⟩ := List.mem_map.mp hf
    apply extensionsCover certificate neighbors emb (preserve emb mem) seed supportUnique
    intro v hv
    simp [seed, hv, fixed emb mem v hv]
  have size := Nat.le_trans (nodup.length_le_of_subset cover)
    (extensionsBound neighbors d degree order seed)
  simpa only [List.length_map, anchoredLength certificate] using size

/-- The weighted binomial sum, recursively equal to
sum_{j<=s} binomial(n,j) * d^j. -/
def supportWeight (d : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, s+1 => supportWeight d n (s+1) + d * supportWeight d n s

def smallSupports {V : Type} : List V → Nat → List (List V)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | v :: rest, s+1 =>
    smallSupports rest (s+1) ++ (smallSupports rest s).map (v :: ·)

theorem smallSupportsCover {V : Type} {vertices support : List V} {s : Nat}
    (sub : support.Sublist vertices) (short : support.length ≤ s) :
    support ∈ smallSupports vertices s := by
  induction vertices generalizing support s with
  | nil =>
    cases sub
    simp [smallSupports]
  | cons v rest ih =>
    cases s with
    | zero =>
      have empty : support = [] := List.length_eq_zero_iff.mp (by omega)
      simp [smallSupports, empty]
    | succ s =>
      cases sub with
      | cons _ tail =>
        exact List.mem_append_left _ (ih tail short)
      | cons_cons _ tail =>
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih tail (by simpa using short), rfl⟩)

theorem smallSupportsSound {V : Type} {vertices support : List V} {s : Nat}
    (member : support ∈ smallSupports vertices s) :
    support.Sublist vertices ∧ support.length ≤ s := by
  induction vertices generalizing support s with
  | nil =>
    simp [smallSupports] at member
    subst support
    simp
  | cons v rest ih =>
    cases s with
    | zero =>
      simp [smallSupports] at member
      subst support
      exact ⟨List.nil_sublist _, Nat.le_refl _⟩
    | succ s =>
      rcases List.mem_append.mp member with skipped | kept
      · obtain ⟨sub, short⟩ := ih skipped
        exact ⟨sub.cons _, short⟩
      · obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp kept
        obtain ⟨sub, short⟩ := ih ht
        exact ⟨sub.cons_cons _, by simpa using short⟩

private theorem factorWeight {V : Type} (d : Nat) (v : V) (sets : List (List V)) :
    (sets.map (fun s => d ^ (v :: s).length)).sum =
      d * (sets.map (fun s => d ^ s.length)).sum := by
  induction sets with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [ih]
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (d ^ s.length) d]

theorem supportWeightCount {V : Type} (d : Nat) (vertices : List V) (s : Nat) :
    ((smallSupports vertices s).map (fun moved => d ^ moved.length)).sum =
      supportWeight d vertices.length s := by
  induction vertices generalizing s with
  | nil => simp [smallSupports, supportWeight]
  | cons v rest ih =>
    cases s with
    | zero => simp [smallSupports, supportWeight]
    | succ s =>
      simp only [smallSupports, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.length_cons, supportWeight]
      have factor := factorWeight d v (smallSupports rest s)
      simp only [List.length_cons] at factor
      rw [factor, ih, ih]

private theorem sumCompare {A : Type} (xs : List A) (f g : A → Nat)
    (pointwise : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head := pointwise x (by simp)
    have tail := ih (fun y hy => pointwise y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Track only restrictions of permutations to the residual. Group
them by moved support and charge d^j extensions for that support. -/
theorem actualAlignmentBound {V P : Type} (vertices : List V) (s d : Nat)
    (alignments : List P) (classes : List V → List P)
    (covered : alignments.length ≤
      ((smallSupports vertices s).map (fun support => (classes support).length)).sum)
    (each : ∀ support ∈ smallSupports vertices s, (classes support).length ≤ d ^ support.length) :
    alignments.length ≤ supportWeight d vertices.length s := by
  refine Nat.le_trans covered ?_
  rw [← supportWeightCount d vertices s]
  exact sumCompare _ _ _ each

/-- The proper-support condition leaves a fixed vertex in the connected
template. The bound counts the actual restricted embeddings directly,
without requiring a separately supplied grouping or enumeration. -/
theorem connectedResidualAlignmentBound {V W : Type} [DecidableEq V] [DecidableEq W]
    (edge : V → V → Prop) (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (uniqueVertices : vertices.Nodup) (s d : Nat) (proper : s < vertices.length)
    (crossing : ∀ remaining, remaining.Sublist vertices → remaining ≠ [] →
      remaining.length < vertices.length →
      ∃ parent child, parent ∉ remaining ∧ child ∈ remaining ∧ edge parent child)
    (neighbors : W → List W) (degree : ∀ y, (neighbors y).length ≤ d)
    (base : V → W) (alignments : List (V → W)) (distinct : alignments.Nodup)
    (moved : ∀ emb ∈ alignments, (vertices.filter fun v => emb v != base v).length ≤ s)
    (preserve : ∀ emb ∈ alignments, ∀ p c, edge p c → emb c ∈ neighbors (emb p)) :
    alignments.length ≤ supportWeight d vertices.length s := by
  classical
  let schedule (support : List V) : List (V × V) :=
    if h : ∃ order, AnchoredOrder edge support order then h.choose else []
  have scheduled (support : List V) (mem : support ∈ smallSupports vertices s) :
      AnchoredOrder edge support (schedule support) := by
    obtain ⟨sub, short⟩ := smallSupportsSound mem
    have orderExists := anchoredOrderExists edge support fun r hr hn =>
      crossing r (hr.trans sub) hn (by have le := hr.length_le; omega)
    simpa [schedule, dif_pos orderExists] using orderExists.choose_spec
  let seed (support : List V) : PartialLabel V W :=
    fun v => if v ∈ support then none else some (base v)
  let choices (support : List V) := extensions neighbors (schedule support) (seed support)
  let allowed := (smallSupports vertices s).flatMap choices
  let encode : (V → W) → PartialLabel V W := fun emb v => some (emb v)
  have injective : Function.Injective encode := by
    intro a b eq
    funext v
    exact Option.some.inj (congrFun eq v)
  have nodup : (alignments.map encode).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp distinct).imp (fun h eq => h (injective eq))
  have cover : alignments.map encode ⊆ allowed := by
    intro f hf
    obtain ⟨emb, mem, rfl⟩ := List.mem_map.mp hf
    let support := vertices.filter fun v => emb v != base v
    have hm : support ∈ smallSupports vertices s :=
      smallSupportsCover List.filter_sublist (moved emb mem)
    refine List.mem_flatMap.mpr ⟨support, hm, ?_⟩
    apply extensionsCover (scheduled support hm) neighbors emb (preserve emb mem)
    · exact List.filter_sublist.nodup uniqueVertices
    · intro v hv
      have fixed : emb v = base v := by
        simpa [support, complete v] using hv
      simp [seed, hv, fixed]
  rw [← List.length_map (f := encode)]
  apply actualAlignmentBound vertices s d (alignments.map encode) choices
  · have length := nodup.length_le_of_subset cover
    simpa [allowed, List.length_flatMap] using length
  · intro support mem
    have limit := extensionsBound neighbors d degree (schedule support) (seed support)
    simpa [choices, anchoredLength (scheduled support mem)] using limit

/-- Hidden exterior bits multiply the number of actual residual
alignments, without counting arbitrary exterior permutation extensions. -/
theorem alignmentAndDeletionBound {V Align : Type} {m s d : Nat}
    (vertices : List V) (allowed : List Align)
    (actual : allowed.length ≤ supportWeight d vertices.length s)
    (classes : List (Align × (Fin m → Bool))) (unique : classes.Nodup)
    (valid : ∀ c ∈ classes, c.1 ∈ allowed) :
    classes.length ≤ supportWeight d vertices.length s * 2 ^ m :=
  Nat.le_trans (SatTseitinAlignment.alignmentClassBound allowed classes unique valid)
    (Nat.mul_le_mul_right _ actual)

/-- Use one support allowance, an exterior-mask allowance, and the
cycle-space allowance to recover the conditional cache lower bound. -/
theorem keysWithRobustAlignmentBudget {k a m q : Nat}
    (run : SatTseitinExpansion.HistoryPrefix k) (budget : k ≤ 3 * run.minForks)
    (loss : a + m + q ≤ k / 3)
    (keys : List (List Nat)) (cover : run.leaves ≤ (keys.map List.sum).sum)
    (classes : ∀ sizes ∈ keys, sizes.length ≤ 2 ^ a * 2 ^ m)
    (aligned : ∀ sizes ∈ keys, ∀ size ∈ sizes, size ≤ 2 ^ q) :
    2 ^ (k / 3 - (a + m + q)) ≤ keys.length := by
  apply SatTseitinFibers.keyCountFromAlignedCovers (a := a + m) run budget loss keys cover
  · intro sizes mem
    rw [Nat.pow_add]
    exact classes sizes mem
  · exact aligned

theorem supportWeightLower (d u s : Nat) (fits : s ≤ u) :
    d ^ s ≤ supportWeight d u s := by
  induction u generalizing s with
  | zero =>
    have eq : s = 0 := by omega
    subst s
    exact Nat.le_refl _
  | succ u ih =>
    cases s with
    | zero => exact Nat.le_refl _
    | succ s =>
      have lower := Nat.mul_le_mul_left d (ih s (by omega))
      rw [Nat.mul_comm d (d ^ s), ← Nat.pow_succ] at lower
      exact Nat.le_trans lower (Nat.le_add_left _ _)

/-- Even with no exterior or cycle-space loss, the weighted support
upper estimate is too large for the k/3 history exponent in the cubic
parameter regime. This does not lower-bound actual alignments. -/
theorem cubicEstimateLimit {u k hidden numerator denominator : Nat}
    (positive : 0 < numerator) (constantBound : numerator ≤ 3 * denominator)
    (proper : denominator * (k + hidden) / numerator ≤ u) :
    2 ^ (k / 3) ≤ supportWeight 3 u (denominator * (k + hidden) / numerator) := by
  have moved : k / 3 ≤ denominator * (k + hidden) / numerator := by
    rw [Nat.le_div_iff_mul_le positive]
    calc
      k / 3 * numerator ≤ k / 3 * (3 * denominator) :=
        Nat.mul_le_mul_left _ constantBound
      _ = denominator * (k / 3 * 3) := by ac_rfl
      _ ≤ denominator * (k + hidden) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.div_mul_le_self k 3) (by omega))
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k / 3))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) moved)
      (supportWeightLower _ _ _ proper))

#print axioms supportFromResidual
#print axioms anchoredOrderExists
#print axioms fixedSupportBound
#print axioms supportWeightCount
#print axioms connectedResidualAlignmentBound
#print axioms alignmentAndDeletionBound
#print axioms keysWithRobustAlignmentBudget
#print axioms cubicEstimateLimit

end SatTseitinRobustAlignment
