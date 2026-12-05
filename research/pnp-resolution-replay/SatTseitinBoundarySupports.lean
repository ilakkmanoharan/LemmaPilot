import SatTseitinRobustAlignment

namespace SatTseitinBoundarySupports

open SatTseitinRobustAlignment

/-- Two distinct anchored neighbors determine their common neighbor
when the host has no quadrilateral. -/
theorem commonNeighborUnique {V : Type} (adj : V → V → Prop)
    (loopless : ∀ v, ¬ adj v v)
    (noFour : ∀ a b x y, a ≠ b → x ≠ y → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      adj a x → adj b x → adj a y → adj b y → False)
    {a b x y : V} (distinctAnchors : a ≠ b)
    (ax : adj a x) (bx : adj b x) (ay : adj a y) (by_ : adj b y) :
    x = y := by
  have different {u w} (link : adj u w) : u ≠ w := by
    intro eq
    subst w
    exact loopless u link
  exact Classical.byContradiction fun neq => noFour a b x y distinctAnchors neq
    (different ax) (different ay) (different bx) (different by_) ax bx ay by_

/-- A candidate support fails if a moved vertex already has two
fixed template neighbors. -/
theorem forcedByTwoAnchors {V : Type} (adj : V → V → Prop)
    (unique : ∀ {a b x y}, a ≠ b → adj a x → adj b x → adj a y → adj b y → x = y)
    (image : V → V) {a b x : V} (distinct : a ≠ b)
    (fixedA : image a = a) (fixedB : image b = b)
    (ax : adj a x) (bx : adj b x)
    (preservesA : adj (image a) (image x)) (preservesB : adj (image b) (image x)) :
    image x = x := by
  rw [fixedA] at preservesA
  rw [fixedB] at preservesB
  exact unique distinct preservesA preservesB ax bx

/-- A fixed anchor with just one available neighbor cannot move that
neighbor. Other host neighbors already have their labels occupied. -/
theorem forcedByOccupiedNeighbors {V : Type} (neighbors : V → List V) (image : V → V)
    (injective : Function.Injective image) {anchor x : V}
    (fixed : image anchor = anchor) (preserve : image x ∈ neighbors (image anchor))
    (occupied : ∀ y ∈ neighbors anchor, y ≠ x → image y = y) :
    image x = x := by
  by_cases hm : image x = x
  · exact hm
  · have atAnchor : image x ∈ neighbors anchor := by simpa [fixed] using preserve
    have same : x = image x := injective (occupied (image x) atAnchor hm).symm
    exact same.symm

/-- A proposed support passes only if neither local condition forces
one of its marked vertices to stay fixed. -/
def PassesBoundary {V : Type} (template : V → V → Prop)
    (neighbors : V → List V) (support : List V) : Prop :=
  (∀ x ∈ support, ∀ a b, a ≠ b → template a x → template b x →
    a ∈ support ∨ b ∈ support) ∧
  (∀ x ∈ support, ∀ a, a ∉ support → template a x →
    ∃ y ∈ neighbors a, y ≠ x ∧ y ∈ support)

theorem actualSupportPasses {V : Type} (template : V → V → Prop)
    (neighbors : V → List V)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ neighbors a → x ∈ neighbors b →
      y ∈ neighbors a → y ∈ neighbors b → x = y)
    (baseEdges : ∀ a x, template a x → x ∈ neighbors a)
    (image : V → V) (injective : Function.Injective image)
    (preserve : ∀ a x, template a x → image x ∈ neighbors (image a))
    (support : List V) (exactSupport : ∀ v, v ∈ support ↔ image v ≠ v) :
    PassesBoundary template neighbors support := by
  classical
  constructor
  · intro x hx a b distinct ax bx
    by_cases ha : a ∈ support
    · exact .inl ha
    · apply Or.inr
      apply Classical.byContradiction
      intro hb
      have fa : image a = a := Classical.byContradiction fun h => ha ((exactSupport a).mpr h)
      have fb : image b = b := Classical.byContradiction fun h => hb ((exactSupport b).mpr h)
      exact (exactSupport x).mp hx
        (forcedByTwoAnchors (fun a x => x ∈ neighbors a) (fun h => unique h)
          image distinct fa fb (baseEdges _ _ ax) (baseEdges _ _ bx)
          (preserve _ _ ax) (preserve _ _ bx))
  · intro x hx a ha ax
    apply Classical.byContradiction
    intro none
    have fa : image a = a := Classical.byContradiction fun h => ha ((exactSupport a).mpr h)
    apply (exactSupport x).mp hx
    apply forcedByOccupiedNeighbors neighbors image injective fa (preserve _ _ ax)
    intro y hy neq
    exact Classical.byContradiction fun moved => none ⟨y, hy, neq, (exactSupport y).mpr moved⟩

/-- A step with one forbidden image, obtained from an anchored
child's original label or an already occupied predecessor label. -/
structure RestrictedStep (V W : Type) where
  parent : V
  child : V
  blocked : PartialLabel V W → Option W

def atAnchor {V W : Type} (base : V → W) (parent child : V) : RestrictedStep V W :=
  ⟨parent, child, fun _ => some (base child)⟩

def afterParent {V W : Type} (parent child predecessor : V) : RestrictedStep V W :=
  ⟨parent, child, fun labels => labels predecessor⟩

def candidates {V W : Type} [DecidableEq W] (neighbors : W → List W)
    (step : RestrictedStep V W) (labels : PartialLabel V W) : List W :=
  match labels step.parent, step.blocked labels with
  | some image, some forbidden =>
    if forbidden ∈ neighbors image then (neighbors image).erase forbidden else []
  | _, _ => []

theorem candidatesBound {V W : Type} [DecidableEq W] (neighbors : W → List W)
    (d : Nat) (degree : ∀ y, (neighbors y).length ≤ d)
    (step : RestrictedStep V W) (labels : PartialLabel V W) :
    (candidates neighbors step labels).length ≤ d - 1 := by
  cases hp : labels step.parent with
  | none => simp [candidates, hp]
  | some image =>
    cases hf : step.blocked labels with
    | none => simp [candidates, hp, hf]
    | some forbidden =>
      by_cases h : forbidden ∈ neighbors image
      · simp only [candidates, hp, hf, if_pos h, List.length_erase_of_mem h]
        exact Nat.sub_le_sub_right (degree image) 1
      · simp [candidates, hp, hf, h]

theorem anchorCandidate {V W : Type} [DecidableEq W] (neighbors : W → List W)
    (base : V → W) (labels : PartialLabel V W) {parent child : V} {target : W}
    (fixed : labels parent = some (base parent))
    (original : base child ∈ neighbors (base parent))
    (mapped : target ∈ neighbors (base parent)) (moved : target ≠ base child) :
    target ∈ candidates neighbors (atAnchor base parent child) labels := by
  simp [candidates, atAnchor, fixed, original, List.mem_erase_of_ne moved, mapped]

theorem predecessorCandidate {V W : Type} [DecidableEq W] (neighbors : W → List W)
    (labels : PartialLabel V W) (image : V → W) (injective : Function.Injective image)
    {parent child predecessor : V} (distinct : child ≠ predecessor)
    (fixedParent : labels parent = some (image parent))
    (fixedPredecessor : labels predecessor = some (image predecessor))
    (occupied : image predecessor ∈ neighbors (image parent))
    (mapped : image child ∈ neighbors (image parent)) :
    image child ∈ candidates neighbors (afterParent parent child predecessor) labels := by
  have different : image child ≠ image predecessor := fun eq => distinct (injective eq)
  simp [candidates, afterParent, fixedParent, fixedPredecessor, occupied,
    List.mem_erase_of_ne different, mapped]

def extensions {V W : Type} [DecidableEq V] [DecidableEq W] (neighbors : W → List W) :
    List (RestrictedStep V W) → PartialLabel V W → List (PartialLabel V W)
  | [], seed => [seed]
  | first :: rest, seed =>
    (candidates neighbors first seed).flatMap fun next =>
      extensions neighbors rest (writeLabel seed first.child next)

private theorem sumLe {A : Type} (xs : List A) (f : A → Nat) (cap : Nat)
    (bound : ∀ a ∈ xs, f a ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := bound x (by simp)
    have hr := ih fun a ha => bound a (by simp [ha])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem extensionsBound {V W : Type} [DecidableEq V] [DecidableEq W]
    (neighbors : W → List W) (d : Nat) (degree : ∀ y, (neighbors y).length ≤ d)
    (steps : List (RestrictedStep V W)) (seed : PartialLabel V W) :
    (extensions neighbors steps seed).length ≤ (d-1) ^ steps.length := by
  induction steps generalizing seed with
  | nil => simp [extensions]
  | cons first rest ih =>
    simp only [extensions, List.length_flatMap, List.length_cons, Nat.pow_succ]
    exact Nat.le_trans (sumLe _ _ _ (fun next _ => ih (writeLabel seed first.child next)))
      (Nat.le_trans (Nat.mul_le_mul_right _ (candidatesBound neighbors d degree first seed))
        (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- A trace carries the fixed anchors and already assigned predecessor
images and certifies a particular embedding through the enumeration. -/
inductive EmbeddingTrace {V W : Type} [DecidableEq V] [DecidableEq W]
    (neighbors : W → List W) (image : V → W) :
    List (RestrictedStep V W) → PartialLabel V W → Prop where
  | done : EmbeddingTrace neighbors image [] (fun v => some (image v))
  | step {first rest seed} (allowed : image first.child ∈ candidates neighbors first seed)
      (tail : EmbeddingTrace neighbors image rest (writeLabel seed first.child (image first.child))) :
      EmbeddingTrace neighbors image (first :: rest) seed

theorem traceIncluded {V W : Type} [DecidableEq V] [DecidableEq W]
    {neighbors : W → List W} {image : V → W} {steps : List (RestrictedStep V W)}
    {seed : PartialLabel V W} (trace : EmbeddingTrace neighbors image steps seed) :
    (fun v => some (image v)) ∈ extensions neighbors steps seed := by
  induction trace with
  | done => simp [extensions]
  | step allowed tail ih =>
    exact List.mem_flatMap.mpr ⟨_, allowed, ih⟩

/-- For each feasible support the anchored schedule spends at most
d-1 choices per moved vertex. -/
theorem alignmentsOnSupport {V W : Type} [DecidableEq V] [DecidableEq W]
    (neighbors : W → List W) (d : Nat) (degree : ∀ y, (neighbors y).length ≤ d)
    (steps : List (RestrictedStep V W)) (seed : PartialLabel V W)
    (images : List (V → W)) (unique : images.Nodup)
    (traced : ∀ image ∈ images, EmbeddingTrace neighbors image steps seed) :
    images.length ≤ (d-1) ^ steps.length := by
  let encode : (V → W) → PartialLabel V W := fun image v => some (image v)
  have inj : Function.Injective encode := by
    intro a b eq
    funext v
    exact Option.some.inj (congrFun eq v)
  have nodup : (images.map encode).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp unique).imp fun h eq => h (inj eq)
  have cover : images.map encode ⊆ extensions neighbors steps seed := by
    intro item hi
    obtain ⟨image, mem, rfl⟩ := List.mem_map.mp hi
    exact traceIncluded (traced image mem)
  simpa only [List.length_map] using
    Nat.le_trans (nodup.length_le_of_subset cover) (extensionsBound neighbors d degree steps seed)

/-- Record the incoming edge for each moved vertex as it is assigned.
Root steps forbid the original label and other steps forbid the
already occupied predecessor image. -/
def withPredecessors {V W : Type} [DecidableEq V] (base : V → W)
    (recorded : PartialLabel V V) : List (V × V) → List (RestrictedStep V W)
  | [] => []
  | (p,c) :: rest =>
    (match recorded p with
     | none => atAnchor base p c
     | some q => afterParent p c q) ::
      withPredecessors base (writeLabel recorded c p) rest

@[simp] theorem withPredecessors_length {V W : Type} [DecidableEq V] (base : V → W)
    (recorded : PartialLabel V V) (steps : List (V × V)) :
    (withPredecessors base recorded steps).length = steps.length := by
  induction steps generalizing recorded with
  | nil => rfl
  | cons e steps ih => simp [withPredecessors, ih]

/-- Annotating an anchored order automatically supplies the exclusions
for any injective embedding with exactly the specified moved support. -/
theorem annotatedTrace {V W : Type} [DecidableEq V] [DecidableEq W]
    {edge : V → V → Prop} {remaining support : List V} {order : List (V × V)}
    (certificate : AnchoredOrder edge remaining order)
    (symmetric : ∀ p c, edge p c → edge c p)
    (neighbors : W → List W) (base image : V → W)
    (injective : Function.Injective image)
    (baseEdges : ∀ p c, edge p c → base c ∈ neighbors (base p))
    (imageEdges : ∀ p c, edge p c → image c ∈ neighbors (image p))
    (exactSupport : ∀ v, v ∈ support ↔ image v ≠ base v)
    (sub : remaining ⊆ support) (nodup : remaining.Nodup)
    (seed : PartialLabel V W) (assigned : ∀ v, v ∉ remaining → seed v = some (image v))
    (recorded : PartialLabel V V)
    (hasRecord : ∀ v, v ∈ support → v ∉ remaining → ∃ p, recorded v = some p)
    (correctRecord : ∀ v p, recorded v = some p → p ∉ remaining ∧ edge v p) :
    EmbeddingTrace neighbors image (withPredecessors base recorded order) seed := by
  induction certificate generalizing seed recorded with
  | nil =>
    have eq : seed = (fun v => some (image v)) := funext fun v => assigned v (by simp)
    rw [eq]
    exact .done
  | @step remaining rest parent child hc hp link tail ih =>
    have childMoved : image child ≠ base child := (exactSupport child).mp (sub hc)
    have allowed : image child ∈ candidates neighbors
        (match recorded parent with
         | none => atAnchor base parent child
         | some q => afterParent parent child q) seed := by
      cases prior : recorded parent with
      | none =>
        have fixed : image parent = base parent := by
          apply Classical.byContradiction
          intro hm
          obtain ⟨q, eq⟩ := hasRecord parent ((exactSupport parent).mpr hm) hp
          rw [prior] at eq
          contradiction
        apply anchorCandidate neighbors base seed (by rw [← fixed]; exact assigned parent hp)
          (baseEdges _ _ link) _ childMoved
        rw [← fixed]
        exact imageEdges _ _ link
      | some q =>
        obtain ⟨hq, outgoing⟩ := correctRecord parent q prior
        have different : child ≠ q := fun eq => hq (eq ▸ hc)
        exact predecessorCandidate neighbors seed image injective different (assigned parent hp)
          (assigned q hq) (imageEdges _ _ outgoing) (imageEdges _ _ link)
    have index : (match recorded parent with
        | none => atAnchor base parent child
        | some q => afterParent parent child q).child = child := by
      cases recorded parent <;> rfl
    have allowedStep : image (match recorded parent with
        | none => atAnchor base parent child
        | some q => afterParent parent child q).child ∈ candidates neighbors
        (match recorded parent with
         | none => atAnchor base parent child
         | some q => afterParent parent child q) seed := by
      rw [index]
      exact allowed
    apply EmbeddingTrace.step allowedStep
    rw [index]
    apply ih (fun _ h => sub (List.mem_of_mem_erase h)) (nodup.erase child)
    · intro v hv
      by_cases eq : v = child
      · simp [writeLabel, eq]
      · have prior : v ∉ remaining := fun h => hv ((nodup.mem_erase_iff).mpr ⟨eq, h⟩)
        simp [writeLabel, eq, assigned v prior]
    · intro v hs hv
      by_cases eq : v = child
      · exact ⟨parent, by simp [writeLabel, eq]⟩
      · have prior : v ∉ remaining := fun h => hv ((nodup.mem_erase_iff).mpr ⟨eq, h⟩)
        obtain ⟨q, hq⟩ := hasRecord v hs prior
        exact ⟨q, by simpa [writeLabel, eq] using hq⟩
    · intro v q h
      by_cases eq : v = child
      · have same : parent = q := by simpa [writeLabel, eq] using h
        subst q
        exact ⟨fun he => hp (List.mem_of_mem_erase he), eq ▸ symmetric _ _ link⟩
      · have original : recorded v = some q := by simpa [writeLabel, eq] using h
        obtain ⟨hq, edge⟩ := correctRecord v q original
        exact ⟨fun he => hq (List.mem_of_mem_erase he), edge⟩

/-- The improved estimate for actual embeddings of a given support.
The schedule can be obtained from connectedness as in the previous module. -/
theorem anchoredInjectiveBound {V W : Type} [DecidableEq V] [DecidableEq W]
    {edge : V → V → Prop} {support : List V} {order : List (V × V)}
    (certificate : AnchoredOrder edge support order) (symmetric : ∀ p c, edge p c → edge c p)
    (neighbors : W → List W) (d : Nat) (degree : ∀ y, (neighbors y).length ≤ d)
    (base : V → W) (baseEdges : ∀ p c, edge p c → base c ∈ neighbors (base p))
    (images : List (V → W)) (unique : images.Nodup) (verticesUnique : support.Nodup)
    (inj : ∀ image ∈ images, Function.Injective image)
    (moves : ∀ image ∈ images, ∀ v, v ∈ support ↔ image v ≠ base v)
    (edges : ∀ image ∈ images, ∀ p c, edge p c → image c ∈ neighbors (image p)) :
    images.length ≤ (d-1)^support.length := by
  let seed : PartialLabel V W := fun v => if v ∈ support then none else some (base v)
  have bound := alignmentsOnSupport neighbors d degree
    (withPredecessors base (fun _ => none) order) seed images unique ?_
  · simpa [anchoredLength certificate] using bound
  · intro image mem
    apply annotatedTrace certificate symmetric neighbors base image (inj image mem)
      baseEdges (edges image mem) (moves image mem) (fun _ h => h) verticesUnique seed
    · intro v hv
      have eq : image v = base v := Classical.byContradiction fun h => hv ((moves image mem v).mpr h)
      simp [seed, hv, eq]
    · intro v h hn
      exact False.elim (hn h)
    · simp

private theorem sumCompare {A : Type} (xs : List A) (f g : A → Nat)
    (pointwise : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := pointwise x (by simp)
    have hr := ih (fun y hy => pointwise y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Count only the supports that survive boundary tests. Each support
can carry its own anchored schedule. -/
theorem feasibleSupportBound {V P : Type} (supports : List (List V)) (images : List P)
    (groups : List V → List P) (d : Nat)
    (covered : images.length ≤ (supports.map fun s => (groups s).length).sum)
    (each : ∀ s ∈ supports, (groups s).length ≤ (d-1)^s.length) :
    images.length ≤ (supports.map fun s => (d-1)^s.length).sum :=
  Nat.le_trans covered (sumCompare _ _ _ each)

/-- A finite filter expressing both necessary boundary tests. -/
def passesB {V : Type} [DecidableEq V] (incident host : V → List V)
    (support : List V) : Bool :=
  support.all fun x => (incident x).all fun a =>
    support.contains a ||
      (((incident x).all fun b => support.contains b || b == a) &&
        (host a).any fun y => y != x && support.contains y)

theorem passesB_complete {V : Type} [DecidableEq V] (incident host : V → List V)
    (support : List V) (pass : PassesBoundary (fun a x => a ∈ incident x) host support) :
    passesB incident host support = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro a ha
  by_cases fixed : a ∈ support
  · simp [fixed]
  · simp only [Bool.or_eq_true, Bool.and_eq_true]
    right
    constructor
    · apply List.all_eq_true.mpr
      intro b hb
      by_cases eq : b = a
      · simp [eq]
      · have moved := (pass.1 x hx a b (Ne.symm eq) ha hb).resolve_left fixed
        simp [moved]
    · obtain ⟨y, hy, different, moved⟩ := pass.2 x hx a fixed ha
      exact List.any_eq_true.mpr ⟨y, hy, by simp [different, moved]⟩

def fixtureNeighbors (v : Fin 32) : List (Fin 32) :=
  ([[8, 23, 29], [15, 24, 29], [7, 21, 30], [4, 8, 16], [3, 6, 19], [6, 9, 31], [4, 5, 25], [2, 11, 22],
    [0, 3, 18], [5, 27, 28], [14, 22, 24], [7, 12, 23], [11, 15, 28], [16, 21, 28], [10, 17, 26], [1, 12, 31],
    [3, 13, 31], [14, 23, 30], [8, 20, 25], [4, 20, 30], [18, 19, 27], [2, 13, 24], [7, 10, 27], [0, 11, 17],
    [1, 10, 21], [6, 18, 26], [14, 25, 29], [9, 20, 22], [9, 12, 13], [0, 1, 26], [2, 17, 19], [5, 15, 16]] : List (List (Fin 32)))[v.val]?.getD []

def threeCuts : List (Nat × Nat) := [(3,4),(5,6),(15,31)]

def fixtureIncident (v : Fin 32) : List (Fin 32) :=
  (fixtureNeighbors v).filter fun w =>
    !threeCuts.contains (min v.val w.val, max v.val w.val)

theorem fixtureTableCorrect : ∀ v w : Fin 32,
    (fixtureNeighbors v).contains w =
      SatTseitinGirth.fixtureEdges.contains (min v.val w.val, max v.val w.val) := by
  decide

private theorem commonListUnique {V : Type} {l : List V} {x y : V}
    (bound : l.length ≤ 1) (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => simp at hx
  | cons a tail =>
    have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
    subst tail
    simp_all

private theorem fixtureIntersection : ∀ a b : Fin 32, a ≠ b →
    ((fixtureNeighbors a).filter (fixtureNeighbors b).contains).length ≤ 1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fixtureSmallSupports :
    ((smallSupports (List.finRange 32) 3).filter (passesB fixtureIncident fixtureNeighbors)) =
      ([[]] : List (List (Fin 32))) := by
  decide

/-- The three-deletion fixture has only the identity alignment among
injective embeddings that move at most three vertices. This theorem
does not assert a support cutoff for every possible alignment. -/
theorem fixtureSmallAlignment (image : Fin 32 → Fin 32)
    (injective : Function.Injective image)
    (preserve : ∀ a x, a ∈ fixtureIncident x → image x ∈ fixtureNeighbors (image a))
    (small : ((List.finRange 32).filter fun x => image x != x).length ≤ 3) :
    image = id := by
  let support := (List.finRange 32).filter fun x => image x != x
  have exactSupport (x : Fin 32) : x ∈ support ↔ image x ≠ x := by simp [support]
  have unique {a b x y : Fin 32} (neq : a ≠ b)
      (ax : x ∈ fixtureNeighbors a) (bx : x ∈ fixtureNeighbors b)
      (ay : y ∈ fixtureNeighbors a) (by_ : y ∈ fixtureNeighbors b) : x = y := by
    exact commonListUnique (fixtureIntersection a b neq)
      (by simp [ax, bx]) (by simp [ay, by_])
  have baseEdges (a x : Fin 32) (h : a ∈ fixtureIncident x) : x ∈ fixtureNeighbors a := by
    have mem : (fixtureNeighbors x).contains a = true := by
      simpa using (List.mem_filter.mp h).1
    rw [fixtureTableCorrect] at mem
    have flip : (fixtureNeighbors a).contains x = true := by
      rw [fixtureTableCorrect, Nat.min_comm, Nat.max_comm]
      exact mem
    simpa using flip
  have pass := actualSupportPasses (fun a x => a ∈ fixtureIncident x) fixtureNeighbors
    (fun h => unique h) baseEdges image injective preserve support exactSupport
  have found : support ∈ (smallSupports (List.finRange 32) 3).filter
      (passesB fixtureIncident fixtureNeighbors) :=
    List.mem_filter.mpr ⟨smallSupportsCover List.filter_sublist small, passesB_complete _ _ _ pass⟩
  rw [fixtureSmallSupports] at found
  have empty : support = [] := by simpa using found
  funext x
  apply Classical.byContradiction
  intro h
  have yes := (exactSupport x).mpr h
  simp [empty] at yes

#print axioms actualSupportPasses
#print axioms anchorCandidate
#print axioms predecessorCandidate
#print axioms anchoredInjectiveBound
#print axioms feasibleSupportBound
#print axioms fixtureSmallAlignment

end SatTseitinBoundarySupports
