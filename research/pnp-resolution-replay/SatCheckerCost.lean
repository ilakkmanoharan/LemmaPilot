import SatDecompositionChecker

namespace SatLogWidth

/-- Count clause headers as well as literals, including empty clauses. -/
def cnfCells : CNF → Nat
  | [] => 0
  | c :: rest => 1 + c.length + cnfCells rest

/-- Structural input cells, counting the empty children explicitly. -/
def treeCells : Tree → Nat
  | .empty => 1
  | .node b f l r => treeCells l + treeCells r + (1 + b.length + cnfCells f)

theorem clauseCount_le_cells (f : CNF) : f.length ≤ cnfCells f := by
  induction f with
  | nil => decide
  | cons c rest ih => simp only [cnfCells, List.length_cons]; omega

theorem literalCount_le_cells (f : CNF) (c : List (Nat × Bool)) (hc : c ∈ f) :
    c.length ≤ cnfCells f := by
  induction f with
  | nil => simp at hc
  | cons h rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [cnfCells]; omega
    · have bound := ih hc
      simp only [cnfCells]
      omega

theorem support_le_cells (t : Tree) : (support t).length ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir =>
    simp only [support, List.length_append, treeCells]
    omega

theorem cnfCells_append (a b : CNF) : cnfCells (a ++ b) = cnfCells a + cnfCells b := by
  induction a with
  | nil => simp [cnfCells]
  | cons c rest ih => simp [cnfCells, ih, Nat.add_assoc]

theorem placedCells_le (t : Tree) : cnfCells (formula t) ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir =>
    simp only [formula, cnfCells_append, treeCells]
    omega

/-- Tests performed by a short-circuit membership scan. -/
def memberVisits (v : Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => if v == x then 1 else 1 + memberVisits v xs

theorem memberVisits_le (v : Nat) (xs : List Nat) :
    memberVisits v xs ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [memberVisits]
  | cons x xs ih =>
    simp only [memberVisits, List.length_cons]
    split <;> omega

def overlapSlots (xs ys allowed : List Nat) : Nat :=
  (xs.length + 1) * (ys.length + allowed.length + 3)

theorem overlapSlots_le (xs ys allowed : List Nat) (k : Nat)
    (hx : xs.length + 1 ≤ k) (hy : ys.length + 1 ≤ k)
    (ha : allowed.length + 1 ≤ k) (_hk : 1 ≤ k) :
    overlapSlots xs ys allowed ≤ 3*k^2 := by
  unfold overlapSlots
  calc
    _ ≤ k * (3*k) := Nat.mul_le_mul hx (by omega)
    _ = _ := by rw [Nat.pow_two]; ac_rfl

/-- Reserve nested membership scans, coverage, and support reconstruction.
    Each support traversal can copy a list at every visited node, so we
    charge a square rather than assuming shared or precomputed supports. -/
def nodeSlots (b : List Nat) (f : CNF) (l r : Tree) : Nat :=
  let k := treeCells (.node b f l r) + 1
  (cnfCells f + 1) * (b.length + 1) +
    overlapSlots (support l) b (bag l) +
    overlapSlots (support r) b (bag r) +
    overlapSlots (support l) (support r) b + 8*k^2

private theorem bagCells (t : Tree) : (bag t).length ≤ treeCells t := by
  cases t with
  | empty => decide
  | node b f l r => simp only [bag, treeCells]; omega

theorem nodeSlots_le (b : List Nat) (f : CNF) (l r : Tree) :
    nodeSlots b f l r ≤ 32 * (treeCells (.node b f l r) + 1)^2 := by
  let k := treeCells (.node b f l r) + 1
  have hsize : k = treeCells l + treeCells r + (1 + b.length + cnfCells f) + 1 := rfl
  have hl := support_le_cells l
  have hr := support_le_cells r
  have bl := bagCells l
  have br := bagCells r
  have hk : 1 ≤ k := by omega
  have lBound := overlapSlots_le (support l) b (bag l) k (by omega) (by omega) (by omega) hk
  have rBound := overlapSlots_le (support r) b (bag r) k (by omega) (by omega) (by omega) hk
  have sBound := overlapSlots_le (support l) (support r) b k (by omega) (by omega) (by omega) hk
  have cBound : (cnfCells f + 1) * (b.length + 1) ≤ k^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold nodeSlots
  change _ + _ + _ + _ + 8*k^2 ≤ 32*k^2
  omega

def treeCheckSlots : Tree → Nat
  | .empty => 1
  | .node b f l r => treeCheckSlots l + treeCheckSlots r + nodeSlots b f l r

theorem treeCheckSlots_le (t : Tree) (n : Nat) (h : treeCells t ≤ n) :
    treeCheckSlots t ≤ treeCells t * (32 * (n+1)^2) := by
  induction t with
  | empty =>
    simp only [treeCheckSlots, treeCells, Nat.one_mul]
    have hp : 1 ≤ (n+1)^2 := Nat.pow_pos (by omega)
    omega
  | node b f l r il ir =>
    have hL : treeCells l ≤ n := by simp only [treeCells] at h; omega
    have hR : treeCells r ≤ n := by simp only [treeCells] at h; omega
    have localBound : nodeSlots b f l r ≤
          (1 + b.length + cnfCells f) * (32 * (n+1)^2) := by
      calc
        _ ≤ 32 * (treeCells (.node b f l r) + 1)^2 := nodeSlots_le b f l r
        _ ≤ 32 * (n+1)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)
        _ ≤ _ := by
          conv => lhs; rw [← Nat.one_mul (32 * (n+1)^2)]
          exact Nat.mul_le_mul_right _ (by omega)
    simp only [treeCheckSlots, treeCells, Nat.add_mul]
    have bound := Nat.add_le_add (Nat.add_le_add (il hL) (ir hR)) localBound
    simpa only [treeCells, Nat.add_mul, Nat.add_assoc] using bound

/-- Reserve both linear scans at every recursive permutation step, even
    if the actual contains check fails before erase runs. -/
def permutationVisits : CNF → CNF → Nat
  | [], _ => 1
  | c :: rest, remaining =>
    2 * remaining.length + 3 + permutationVisits rest (remaining.erase c)

theorem permutationVisits_le (placed input : CNF) :
    permutationVisits placed input ≤ (placed.length+1) * (2*input.length+3) := by
  induction placed generalizing input with
  | nil => simp [permutationVisits]
  | cons c rest ih =>
    have he : (input.erase c).length ≤ input.length := List.length_erase_le
    have next := Nat.le_trans (ih (input.erase c))
      (Nat.mul_le_mul_left (rest.length+1)
        (show 2*(input.erase c).length+3 ≤ 2*input.length+3 by omega))
    simp only [permutationVisits, List.length_cons, Nat.add_mul, Nat.one_mul]
    simp only [Nat.add_mul, Nat.one_mul] at next
    omega

/-- List.isPerm uses one contains and one erase scan per placed clause.
    Pay for both scans and their clause comparisons, even on rejection. -/
def permutationSlots (f : CNF) (t : Tree) : Nat :=
  8 * ((cnfCells f + 1) * (treeCells t + 1) * (treeCells t + 1))

theorem permutationCharge_le (f : CNF) (t : Tree) :
    permutationVisits (formula t) f * (treeCells t + 1) ≤ permutationSlots f t := by
  have hf := clauseCount_le_cells f
  have ht := Nat.le_trans (clauseCount_le_cells (formula t)) (placedCells_le t)
  calc
    _ ≤ ((formula t).length+1) * (2*f.length+3) * (treeCells t+1) :=
      Nat.mul_le_mul_right _ (permutationVisits_le (formula t) f)
    _ ≤ (treeCells t+1) * (8*(cnfCells f+1)) * (treeCells t+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by unfold permutationSlots; ac_rfl

def checkerSlots (f : CNF) (t : Tree) : Nat :=
  treeCheckSlots t + permutationSlots f t + 8 * (treeCells t + 1)^2

theorem checkerSlots_le (f : CNF) (t : Tree) (n : Nat)
    (hf : cnfCells f ≤ n) (ht : treeCells t ≤ n) :
    checkerSlots f t ≤ 48 * (n+1)^3 := by
  have h₁ := treeCheckSlots_le t n ht
  have h₂ : permutationSlots f t ≤ 8 * ((n+1)*(n+1)*(n+1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  have h₃ : 8 * (treeCells t+1)^2 ≤ 8 * (n+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h₄ : 8 * (n+1)^2 ≤ 8*(n+1)^3 := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h₅ : treeCells t * (32 * (n+1)^2) ≤ 32 * (n+1)^3 := by
    calc
      _ ≤ (n+1) * (32 * (n+1)^2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [show 3 = 2+1 by decide, Nat.pow_add, Nat.pow_one]; ac_rfl
  have h₆ : 8 * ((n+1)*(n+1)*(n+1)) = 8*(n+1)^3 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  unfold checkerSlots
  omega

/-- Charge at most c*(n+1) bit operations per token operation for an
    explicit bit encoding of length n. This pays for identifier and
    width-cap comparisons and for bounded-size list bookkeeping. -/
def checkerBitWork (f : CNF) (t : Tree) (n c : Nat) : Nat :=
  checkerSlots f t * (c * (n+1))

theorem checker_bit_bound (f : CNF) (t : Tree) (n c : Nat)
    (hf : cnfCells f ≤ n) (ht : treeCells t ≤ n) :
    checkerBitWork f t n c ≤ 48*c*(n+1)^4 := by
  unfold checkerBitWork
  calc
    _ ≤ (48*(n+1)^3) * (c*(n+1)) := Nat.mul_le_mul_right _ (checkerSlots_le f t n hf ht)
    _ = _ := by rw [show 4 = 3+1 by decide, Nat.pow_add, Nat.pow_one]; ac_rfl

#print axioms checker_bit_bound

end SatLogWidth
