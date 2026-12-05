import SatDecompositionChecker

namespace SatLogWidth

inductive BitTrie where
  | empty
  | node (terminal : Bool) (zero one : BitTrie)

namespace BitTrie

def contains : BitTrie → List Bool → Bool
  | .empty, _ => false
  | .node terminal _ _, [] => terminal
  | .node _ zero _, false :: rest => contains zero rest
  | .node _ _ one, true :: rest => contains one rest

def insert (trie : BitTrie) : List Bool → BitTrie
  | [] =>
    match trie with
    | .empty => .node true .empty .empty
    | .node _ zero one => .node true zero one
  | false :: rest =>
    match trie with
    | .empty => .node false (insert .empty rest) .empty
    | .node terminal zero one => .node terminal (insert zero rest) one
  | true :: rest =>
    match trie with
    | .empty => .node false .empty (insert .empty rest)
    | .node terminal zero one => .node terminal zero (insert one rest)

theorem contains_insert (t : BitTrie) (key query : List Bool) :
    (t.insert key).contains query = ((key == query) || t.contains query) := by
  induction key generalizing t query with
  | nil =>
    cases t <;> cases query with
    | nil => rfl
    | cons bit rest => cases bit <;> rfl
  | cons bit key ih =>
    cases bit <;> cases t <;> cases query with
    | nil => rfl
    | cons b rest =>
      cases b <;> simp [insert, contains, ih]

def build : List (List Bool) → BitTrie
  | [] => .empty
  | key :: rest => (build rest).insert key

theorem contains_build (keys : List (List Bool)) (q : List Bool) :
    (build keys).contains q = true ↔ q ∈ keys := by
  induction keys with
  | nil => simp [build, contains]
  | cons key rest ih => simp only [build, contains_insert, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]; exact or_congr (eq_comm) Iff.rfl

end BitTrie

def childIndex (parent child : List Nat) (rs : List Assignment) : BitTrie :=
  let shared := child.filter (fun v => parent.contains v)
  BitTrie.build (rs.map (fun a => shared.map a))

/-- The intersection is computed once per edge and reused for parent queries. -/
def indexedTable : Tree → List Assignment
  | .empty => rows []
  | .node b f l r =>
    let sharedL := (bag l).filter (fun v => b.contains v)
    let sharedR := (bag r).filter (fun v => b.contains v)
    let left := BitTrie.build ((indexedTable l).map (fun a => sharedL.map a))
    let right := BitTrie.build ((indexedTable r).map (fun a => sharedR.map a))
    (rows b).filter fun a =>
      readback f a && left.contains (sharedL.map a) && right.contains (sharedR.map a)

theorem indexed_match (parent child : List Nat) (rs : List Assignment) (a : Assignment) :
    (childIndex parent child rs).contains (overlapKey parent child a) =
      rs.any (compatible parent child a) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  change (BitTrie.build (rs.map (overlapKey parent child))).contains _ = true ↔ _
  simp only [BitTrie.contains_build, List.mem_map]
  constructor
  · rintro ⟨row, hr, he⟩
    exact ⟨row, hr, (overlapKey_spec _ _ _ _).mp he.symm⟩
  · rintro ⟨row, hr, he⟩
    exact ⟨row, hr, ((overlapKey_spec _ _ _ _).mpr he).symm⟩

theorem indexedTable_eq (t : Tree) : indexedTable t = table t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    simp only [indexedTable, table, il, ir]
    congr 1
    funext a
    rw [← indexed_match b (bag l), ← indexed_match b (bag r)]
    rfl

def checkedIndexedSAT (f : CNF) (t : Tree) (cap : Nat) : Option Bool :=
  if checkDecomposition f t cap then some (!(indexedTable t).isEmpty) else none

theorem checkedIndexedSAT_eq (f : CNF) (t : Tree) (cap : Nat) :
    checkedIndexedSAT f t cap = checkedSAT f t cap := by
  simp [checkedIndexedSAT, indexedTable_eq, checkedSAT, decideSAT]


namespace BitTrie

/-- Number of recursive tests in a lookup, including its terminal test. -/
def lookupSteps : BitTrie → List Bool → Nat
  | .empty, _ => 1
  | .node _ _ _, [] => 1
  | .node _ zero _, false :: rest => 1 + lookupSteps zero rest
  | .node _ _ one, true :: rest => 1 + lookupSteps one rest

theorem lookupSteps_le (t : BitTrie) (key : List Bool) :
    t.lookupSteps key ≤ key.length + 1 := by
  induction key generalizing t with
  | nil => cases t <;> simp [lookupSteps]
  | cons bit rest ih =>
    cases t with
    | empty => simp [lookupSteps]
    | node terminal zero one =>
      cases bit <;> simp only [lookupSteps, List.length_cons]
      · have h := ih zero
        omega
      · have h := ih one
        omega

/-- Insert follows one recursive call for each bit and one terminal call. -/
def insertSteps : List Bool → Nat
  | [] => 1
  | _ :: rest => 1 + insertSteps rest

theorem insertSteps_eq (key : List Bool) : insertSteps key = key.length + 1 := by
  induction key with
  | nil => rfl
  | cons bit rest ih => simp only [insertSteps, ih, List.length_cons]; omega

end BitTrie

theorem overlapKey_length_le (parent child : List Nat) (a : Assignment) :
    (overlapKey parent child a).length ≤ child.length := by
  simp only [overlapKey, List.length_map]
  exact List.length_filter_le _ _

/-- One slot for node overhead, one per candidate row, one per child row
    inserted, and up to two deterministic lookups per parent row. -/
def indexedSlots : Tree → Nat
  | .empty => 1
  | .node b _ l r =>
    let candidates := (rows b).length
    indexedSlots l + indexedSlots r + (1 + 3*candidates +
      (indexedTable l).length + (indexedTable r).length)

private theorem bag_le_width (t : Tree) : (bag t).length ≤ width t := by
  cases t with
  | empty => decide
  | node b f l r => exact Nat.le_max_left _ _

theorem indexedSlots_le (t : Tree) (w : Nat) (hw : width t ≤ w) :
    indexedSlots t ≤ nodes t * (6 * 2^w) := by
  have positive : 1 ≤ 2^w := Nat.pow_pos (by decide)
  induction t with
  | empty => simp only [indexedSlots, nodes, Nat.one_mul]; omega
  | node b f l r il ir =>
    simp only [width, Nat.max_le] at hw
    have hB : (rows b).length ≤ 2^w := by
      rw [rows_length]
      exact Nat.pow_le_pow_right (by decide) hw.1
    have hL : (indexedTable l).length ≤ 2^w := by
      rw [indexedTable_eq]
      exact Nat.le_trans (table_length_le l) (Nat.pow_le_pow_right (by decide)
        (Nat.le_trans (bag_le_width l) hw.2.1))
    have hR : (indexedTable r).length ≤ 2^w := by
      rw [indexedTable_eq]
      exact Nat.le_trans (table_length_le r) (Nat.pow_le_pow_right (by decide)
        (Nat.le_trans (bag_le_width r) hw.2.2))
    have localBound : 1 + 3*(rows b).length + (indexedTable l).length +
        (indexedTable r).length ≤ 6 * 2^w := by omega
    simp only [indexedSlots, nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add (il hw.2.1) (ir hw.2.2)) localBound

/-- As in the scan model, a slot is charged c*(n+1)^3 bit operations.
    Trie insertion and lookup take at most one step per bit plus one. -/
def chargedIndexedWork (t : Tree) (n c : Nat) : Nat :=
  indexedSlots t * (c * (n+1)^3)

theorem indexed_log_width_work (t : Tree) (n k c : Nat)
    (hn : nodes t ≤ n+1) (hw : width t ≤ k * (n+1).log2) :
    chargedIndexedWork t n c ≤ 6*c*(n+1)^(k+4) := by
  have hb : 2 ^ width t ≤ (n+1)^k := by
    calc
      2 ^ width t ≤ 2 ^ (k * (n+1).log2) := Nat.pow_le_pow_right (by decide) hw
      _ = (2 ^ (n+1).log2)^k := by rw [Nat.mul_comm k, Nat.pow_mul]
      _ ≤ (n+1)^k := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  unfold chargedIndexedWork
  calc
    _ ≤ (nodes t * (6 * 2^width t)) * (c * (n+1)^3) :=
      Nat.mul_le_mul_right _ (indexedSlots_le t (width t) (Nat.le_refl _))
    _ ≤ ((n+1) * (6 * (n+1)^k)) * (c * (n+1)^3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ hb))
    _ = _ := by
      rw [show k+4 = k+3+1 by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      ac_rfl

example : checkedIndexedSAT (formula (exampleTree true)) (exampleTree true) 1 = some true := by decide
example : checkedIndexedSAT (formula (exampleTree false)) (exampleTree false) 1 = some false := by decide
example : checkedIndexedSAT [] (exampleTree true) 1 = none := by decide

#print axioms indexedTable_eq
#print axioms checkedIndexedSAT_eq
#print axioms indexed_log_width_work

end SatLogWidth
