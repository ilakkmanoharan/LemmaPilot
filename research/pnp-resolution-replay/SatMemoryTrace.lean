import SatBitMachine

namespace SatLogWidth.MemoryTrace

open Encoded

/-- The grammar stack is explicit. Every successful action reads exactly one
    input bit and replaces the top stack cell by at most four cells. -/
inductive Task
  | numeral | digit | literal | bag | clause | cnf | tree
  deriving DecidableEq, Repr

def advance : Task → Bool → List Task → List Task
  | .numeral, false, s => s
  | .numeral, true, s => .digit :: .numeral :: s
  | .digit, _, s => s
  | .literal, _, s => .numeral :: s
  | .bag, false, s => s
  | .bag, true, s => .numeral :: .bag :: s
  | .clause, false, s => s
  | .clause, true, s => .literal :: .clause :: s
  | .cnf, false, s => s
  | .cnf, true, s => .clause :: .cnf :: s
  | .tree, false, s => s
  | .tree, true, s => .bag :: .cnf :: .tree :: .tree :: s

def shape : Bits → List Task → Bool
  | [], s => s.isEmpty
  | _ :: _, [] => false
  | bit :: rest, task :: s => shape rest (advance task bit s)

def shapeSteps : Bits → List Task → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | bit :: rest, task :: s => 1 + shapeSteps rest (advance task bit s)

theorem shapeSteps_le (bits : Bits) (stack : List Task) :
    shapeSteps bits stack ≤ bits.length+1 := by
  induction bits generalizing stack with
  | nil => simp [shapeSteps]
  | cons b rest ih =>
    cases stack with
    | nil => simp [shapeSteps]
    | cons t s =>
      have h := ih (advance t b s)
      simp only [shapeSteps, List.length_cons]
      omega

theorem shapeNat (n : Nat) (rest : Bits) (s : List Task) :
    shape (putNat n ++ rest) (.numeral :: s) = shape rest s := by
  rw [putNat]
  split
  · rfl
  · rename_i hn
    have smaller : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
    simp only [List.cons_append, shape, advance]
    exact shapeNat (n / 2) rest s
termination_by n
decreasing_by exact smaller

private theorem shapeList (put : α → Bits) (entry container : Task)
    (step₀ : ∀ s, advance container false s = s)
    (step₁ : ∀ s, advance container true s = entry :: container :: s)
    (entrySpec : ∀ x rest s, shape (put x ++ rest) (entry :: s) = shape rest s)
    (xs : List α) (rest : Bits) (s : List Task) :
    shape (putList put xs ++ rest) (container :: s) = shape rest s := by
  induction xs with
  | nil => simp only [putList, List.cons_append, List.nil_append, shape, step₀]
  | cons x xs ih =>
    simp only [putList, List.cons_append, List.append_assoc, shape, step₁, entrySpec, ih]

private theorem shapeLiteral (l : Nat × Bool) (rest : Bits) (s : List Task) :
    shape (putLit l ++ rest) (.literal :: s) = shape rest s := by
  simp only [putLit, List.cons_append, shape, advance, shapeNat]

private theorem shapeClause (c : List (Nat × Bool)) (rest : Bits) (s : List Task) :
    shape (putList putLit c ++ rest) (.clause :: s) = shape rest s :=
  shapeList putLit .literal .clause (fun _ => rfl) (fun _ => rfl) shapeLiteral c rest s

private theorem shapeCNF (f : CNF) (rest : Bits) (s : List Task) :
    shape (putCNF f ++ rest) (.cnf :: s) = shape rest s :=
  shapeList (putList putLit) .clause .cnf (fun _ => rfl) (fun _ => rfl) shapeClause f rest s

private theorem shapeTree (t : Tree) (rest : Bits) (s : List Task) :
    shape (putTree t ++ rest) (.tree :: s) = shape rest s := by
  induction t generalizing rest s with
  | empty => rfl
  | node b f l r il ir =>
    have hbag := shapeList putNat .numeral .bag (fun _ => rfl) (fun _ => rfl) shapeNat
    simp only [putTree, List.cons_append, List.append_assoc, shape, advance,
      hbag, shapeCNF, il, ir]

def packetShape (bits : Bits) : Bool := shape bits [.numeral, .cnf, .tree]

theorem packetShape_encode (p : Packet) : packetShape (encode p) = true := by
  simp only [packetShape, encode, List.append_assoc, shapeNat, shapeCNF]
  simpa only [List.append_nil, shape, List.isEmpty_nil] using shapeTree p.cert [] []

def stackDecode (bits : Bits) : Option Packet :=
  if packetShape bits then BitMachine.machineDecode bits else none

theorem stackDecode_eq (bits : Bits) : stackDecode bits = decode bits := by
  unfold stackDecode
  rw [BitMachine.machineDecode_eq]
  cases hd : decode bits with
  | none => simp
  | some p =>
    have enc := decode_canonical bits p hd
    rw [← enc, packetShape_encode]
    simp

/-- A checker visit stores only the remaining trees. The local action reads
    the same supports and clause lists as the previously verified checker. -/
def checkLocal : Tree → Bool
  | .empty => true
  | .node b f l r => checkCovered f b &&
      checkOverlap (support l) b (bag l) &&
      checkOverlap (support r) b (bag r) &&
      checkOverlap (support l) (support r) b

def checkWorklist : Nat → List Tree → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel+1, .empty :: rest => checkWorklist fuel rest
  | fuel+1, (.node b f l r) :: rest =>
    checkLocal (.node b f l r) && checkWorklist fuel (l :: r :: rest)

def pendingNodes (s : List Tree) : Nat := (s.map nodes).sum

theorem checkWorklist_eq (fuel : Nat) (s : List Tree) (h : pendingNodes s ≤ fuel) :
    checkWorklist fuel s = s.all checkTree := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | nil => rfl
    | cons t rest =>
      cases t <;> simp only [pendingNodes, List.map_cons, List.sum_cons, nodes] at h <;> omega
  | succ fuel ih =>
    cases s with
    | nil => rfl
    | cons t rest =>
      cases t with
      | empty =>
        have h' : pendingNodes rest ≤ fuel := by
          simp only [pendingNodes, List.map_cons, List.sum_cons, nodes] at h ⊢
          omega
        simpa [checkWorklist, List.all_cons, checkTree] using ih rest h'
      | node b f l r =>
        have h' : pendingNodes (l :: r :: rest) ≤ fuel := by
          simp only [pendingNodes, List.map_cons, List.sum_cons, nodes] at h ⊢
          omega
        simp only [checkWorklist, ih _ h', checkLocal, List.all_cons, checkTree]
        ac_rfl

def stackCheck (f : CNF) (t : Tree) (cap : Nat) : Bool :=
  checkWorklist (nodes t) [t] && (formula t).isPerm f && decide (width t ≤ cap)

theorem stackCheck_eq (f : CNF) (t : Tree) (cap : Nat) :
    stackCheck f t cap = checkDecomposition f t cap := by
  unfold stackCheck checkDecomposition
  rw [checkWorklist_eq (nodes t) [t] (by simp [pendingNodes])]
  simp


/-- A sparse, bit-addressed RAM. A trie key is its root-to-node address,
    with an implicit terminator to distinguish a key from its prefixes.
    Only terminal cells are written. Interior nodes need no allocated cell. -/
abbrev Heap := Bits → Bool

def emptyHeap : Heap := fun _ => false

def store (heap : Heap) (address : Bits) (value : Bool) : Heap :=
  fun query => if query == address then value else heap query

inductive RamOp
  | read (address : Bits)
  | write (address : Bits) (value : Bool)

def RamOp.address : RamOp → Bits
  | .read address | .write address _ => address

def RamOp.bitCost (op : RamOp) : Nat := op.address.length+2

def interpret : List RamOp → Heap → Heap × List Bool
  | [], heap => (heap, [])
  | .write address value :: rest, heap => interpret rest (store heap address value)
  | .read address :: rest, heap =>
    let (finalHeap, answers) := interpret rest heap
    (finalHeap, heap address :: answers)

def writes (keys : List Bits) : List RamOp := keys.map fun key => .write key true

def allocate (keys : List Bits) : Heap := (interpret (writes keys) emptyHeap).1

private theorem interpret_writes (keys : List Bits) (heap : Heap) (query : Bits) :
    (interpret (writes keys) heap).1 query = ((keys.contains query) || heap query) := by
  induction keys generalizing heap with
  | nil => simp [writes, interpret]
  | cons k ks ih =>
    change (interpret (writes ks) (store heap k true)).1 query = _
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [store, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, beq_iff_eq]
    by_cases he : query = k <;> simp [he, or_comm]

theorem allocate_spec (keys : List Bits) (key : Bits) :
    allocate keys key = true ↔ key ∈ keys := by
  unfold allocate
  rw [interpret_writes]
  simp [emptyHeap]

theorem read_after_writes (keys : List Bits) (key : Bits) :
    (interpret [RamOp.read key] (allocate keys)).2 =
      [(BitTrie.build keys).contains key] := by
  change [allocate keys key] = _
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [allocate_spec, BitTrie.contains_build]

def addressedLookup (keys : List Bits) (key : Bits) : Bool :=
  (interpret [RamOp.read key] (allocate keys)).2.head!

theorem addressedLookup_eq (keys : List Bits) (key : Bits) :
    addressedLookup keys key = (BitTrie.build keys).contains key := by
  unfold addressedLookup
  rw [read_after_writes]
  rfl

def ramTable : Tree → List Assignment
  | .empty => rows []
  | .node b f l r =>
    let sharedL := (bag l).filter (fun v => b.contains v)
    let sharedR := (bag r).filter (fun v => b.contains v)
    let left := allocate ((ramTable l).map (fun a => sharedL.map a))
    let right := allocate ((ramTable r).map (fun a => sharedR.map a))
    (rows b).filter fun a =>
      readback f a && left (sharedL.map a) && right (sharedR.map a)

private theorem allocate_eq_trie (keys : List Bits) (key : Bits) :
    allocate keys key = (BitTrie.build keys).contains key :=
  Bool.eq_iff_iff.mpr ((allocate_spec keys key).trans (BitTrie.contains_build keys key).symm)

theorem ramTable_eq (t : Tree) : ramTable t = indexedTable t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    simp only [ramTable, indexedTable, allocate_eq_trie, il, ir]

def memoryRun (bits : Bits) (k : Nat) : Option Bool := do
  let p ← stackDecode bits
  if stackCheck p.cnf p.cert (limitedCap bits p k) then
    some (!(ramTable p.cert).isEmpty)
  else none

theorem memoryRun_eq (bits : Bits) (k : Nat) : memoryRun bits k = Encoded.run bits k := by
  simp only [memoryRun, stackDecode_eq, stackCheck_eq, ramTable_eq, Encoded.run, checkedIndexedSAT]

/-- A fixed schedule runs both child probes for every parent row, even
    when an earlier Boolean test suffices. Each edge has its own heap. -/
def edgeTrace (shared : List Nat) (child parent : List Assignment) : List RamOp :=
  writes (child.map (fun a => shared.map a)) ++
    parent.map (fun a => .read (shared.map a))

private theorem interpret_append (a b : List RamOp) (heap : Heap) :
    interpret (a ++ b) heap =
      let (mid, x) := interpret a heap
      let (last, y) := interpret b mid
      (last, x ++ y) := by
  induction a generalizing heap with
  | nil => cases h : interpret b heap <;> simp [interpret, h]
  | cons op rest ih =>
    cases op with
    | write address value => exact ih (store heap address value)
    | read address =>
      simp only [List.cons_append, interpret, ih]

private theorem interpret_reads (keys : List Bits) (heap : Heap) :
    interpret (keys.map RamOp.read) heap = (heap, keys.map heap) := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp [interpret, ih]

private theorem writes_silent (keys : List Bits) (heap : Heap) :
    (interpret (writes keys) heap).2 = [] := by
  induction keys generalizing heap with
  | nil => rfl
  | cons k keys ih => exact ih (store heap k true)

theorem edgeTrace_answers (shared : List Nat) (child parent : List Assignment) :
    (interpret (edgeTrace shared child parent) emptyHeap).2 =
      parent.map (fun a => (BitTrie.build (child.map (fun c => shared.map c))).contains
        (shared.map a)) := by
  unfold edgeTrace
  rw [interpret_append]
  have h := writes_silent (child.map (fun a => shared.map a)) emptyHeap
  have hs := interpret_reads (parent.map (fun a => shared.map a))
    (allocate (child.map (fun a => shared.map a)))
  change (interpret (writes (child.map (fun a => shared.map a))) emptyHeap).2 ++
    (interpret (parent.map (fun a => RamOp.read (shared.map a)))
      (allocate (child.map (fun a => shared.map a)))).2 = _
  rw [h, List.nil_append]
  simp only [List.map_map, Function.comp_def] at hs
  rw [hs]
  simp only [allocate_eq_trie]

def tableTrace : Tree → List RamOp
  | .empty => []
  | .node b _ l r =>
    let ls := (bag l).filter (fun v => b.contains v)
    let rs := (bag r).filter (fun v => b.contains v)
    let candidates := rows b
    tableTrace l ++ tableTrace r ++ edgeTrace ls (ramTable l) candidates ++
      edgeTrace rs (ramTable r) candidates

def traceCost (trace : List RamOp) : Nat := (trace.map RamOp.bitCost).sum

theorem traceCost_append (a b : List RamOp) :
    traceCost (a ++ b) = traceCost a + traceCost b := by
  simp [traceCost, List.sum_append]

private theorem sum_const (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem edgeTrace_cost (shared : List Nat) (child parent : List Assignment) :
    traceCost (edgeTrace shared child parent) =
      (child.length + parent.length) * (shared.length+2) := by
  rw [edgeTrace, traceCost_append]
  simp only [traceCost, writes, List.map_map, Function.comp_def, RamOp.bitCost,
    RamOp.address, List.length_map, sum_const, Nat.add_mul]

private theorem bag_le (t : Tree) : (bag t).length ≤ width t := by
  cases t with
  | empty => decide
  | node b f l r => exact Nat.le_max_left _ _

theorem tableTrace_cost (t : Tree) (w : Nat) (hw : width t ≤ w) :
    traceCost (tableTrace t) ≤ indexedSlots t * (w+2) := by
  induction t with
  | empty => simp [tableTrace, traceCost, indexedSlots]
  | node b f l r il ir =>
    simp only [width, Nat.max_le] at hw
    have hl : ((bag l).filter (fun v => b.contains v)).length ≤ w :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (bag_le l) hw.2.1)
    have hr : ((bag r).filter (fun v => b.contains v)).length ≤ w :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (bag_le r) hw.2.2)
    have lc := Nat.mul_le_mul_left ((ramTable l).length + (rows b).length)
      (Nat.add_le_add_right hl 2)
    have rc := Nat.mul_le_mul_left ((ramTable r).length + (rows b).length)
      (Nat.add_le_add_right hr 2)
    have sub := Nat.add_le_add (Nat.add_le_add (il hw.2.1) (ir hw.2.2)) lc
    have total := Nat.add_le_add sub rc
    simp only [tableTrace, traceCost_append, edgeTrace_cost, indexedSlots,
      ramTable_eq, Nat.add_mul] at total ⊢
    have extra : 2 * (rows b).length * (w+2) ≤ 3 * (rows b).length * (w+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    rw [Nat.mul_assoc] at extra
    omega

#print axioms stackDecode_eq
#print axioms stackCheck_eq
#print axioms memoryRun_eq
#print axioms tableTrace_cost


/-- Count visits actually made by the short-circuiting checker worklist.
    This does not charge the operations within checkLocal. -/
def checkerVisits : Nat → List Tree → Nat
  | _, [] | 0, _ => 0
  | fuel+1, .empty :: rest => 1 + checkerVisits fuel rest
  | fuel+1, (.node b f l r) :: rest =>
    1 + if checkLocal (.node b f l r) then checkerVisits fuel (l :: r :: rest) else 0

theorem checkerVisits_le (fuel : Nat) (s : List Tree) : checkerVisits fuel s ≤ fuel := by
  induction fuel generalizing s with
  | zero => cases s <;> simp [checkerVisits]
  | succ fuel ih =>
    cases s with
    | nil => simp [checkerVisits]
    | cons t rest =>
      cases t with
      | empty => have h := ih rest; simp only [checkerVisits]; omega
      | node b f l r =>
        have h := ih (l :: r :: rest)
        simp only [checkerVisits]
        split <;> omega

private theorem treeCells_pos (t : Tree) : 1 ≤ treeCells t := by
  cases t with
  | empty => decide
  | node b f l r => simp only [treeCells]; omega

private theorem width_le_cells (t : Tree) : width t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [width, treeCells, Nat.max_le]; omega

private theorem nodes_le_treeSlots (t : Tree) : nodes t ≤ treeCheckSlots t := by
  induction t with
  | empty => decide
  | node b f l r il ir =>
    have p : 1 ≤ (treeCells (.node b f l r)+1)^2 := Nat.pow_pos (by omega)
    have h : 1 ≤ nodeSlots b f l r :=
      Nat.le_trans (show 1 ≤ 8*(treeCells (.node b f l r)+1)^2 by omega)
        (Nat.le_add_left _ _)
    simp only [nodes, treeCheckSlots]
    omega

private theorem nodes_le_checkerWork (f : CNF) (t : Tree) (n : Nat) :
    nodes t ≤ checkerBitWork f t n 1 := by
  have h := nodes_le_treeSlots t
  unfold checkerBitWork
  have h' : treeCheckSlots t ≤ checkerSlots f t := by unfold checkerSlots; omega
  calc
    _ ≤ checkerSlots f t := Nat.le_trans h h'
    _ ≤ _ := by simp [Nat.mul_succ, Nat.add_comm]

private theorem treeTrace_le_indexedWork (t : Tree) (n : Nat) (h : treeCells t ≤ n) :
    traceCost (tableTrace t) ≤ chargedIndexedWork t n 1 := by
  have hw : width t ≤ n := Nat.le_trans (width_le_cells t) h
  have hn : 1 ≤ n := Nat.le_trans (treeCells_pos t) h
  have h₂ : (n+1)*2 ≤ (n+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₃ : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hl : n+2 ≤ (n+1)^3 := by omega
  exact Nat.le_trans (tableTrace_cost t n hw)
    (by simpa [chargedIndexedWork] using Nat.mul_le_mul_left (indexedSlots t) hl)

/-- The proved trace covers the grammar stack, checker node scheduling and
    trie-terminal RAM operations. It excludes the host operations inside
    parser construction, local checks and row/key generation. Stack steps
    here cost one unit; a RAM action pays for its entire bit address. -/
def coveredTraceCost (bits : Bits) (k : Nat) : Nat :=
  shapeSteps bits [.numeral, .cnf, .tree] +
    match stackDecode bits with
    | none => 0
    | some p =>
      checkerVisits (nodes p.cert) [p.cert] +
        if stackCheck p.cnf p.cert (limitedCap bits p k) then traceCost (tableTrace p.cert)
        else 0

theorem coveredTrace_le_packetLedger (bits : Bits) (k : Nat) :
    coveredTraceCost bits k ≤ packetBitWork bits k 1 := by
  have sh := shapeSteps_le bits [.numeral, .cnf, .tree]
  have sh' : shapeSteps bits [.numeral, .cnf, .tree] ≤ 1 * (bits.length+1)^3 :=
    Nat.le_trans sh (by
      simpa only [Nat.pow_one, Nat.one_mul] using
        (Nat.pow_le_pow_right (show bits.length+1 > 0 by omega) (show 1 ≤ 3 by decide)))
  unfold coveredTraceCost packetBitWork
  rw [stackDecode_eq]
  cases hd : decode bits with
  | none => simpa using sh'
  | some p =>
    have enc := congrArg List.length (decode_canonical bits p hd)
    have ht : treeCells p.cert ≤ bits.length := by
      have h := treeBits_ge p.cert
      simp only [encode, List.length_append] at enc
      omega
    have c := Nat.le_trans (checkerVisits_le (nodes p.cert) [p.cert])
      (nodes_le_checkerWork p.cnf p.cert bits.length)
    simp only [stackCheck_eq]
    apply Nat.add_le_add sh'
    apply Nat.add_le_add c
    split
    · exact treeTrace_le_indexedWork _ _ ht
    · exact Nat.le_refl _

theorem coveredTrace_polynomial (bits : Bits) (k : Nat) :
    coveredTraceCost bits k ≤ 55*(bits.length+1)^(k+4) := by
  have h := Nat.le_trans (coveredTrace_le_packetLedger bits k) (packet_bit_bound bits k 1)
  simpa using h

#print axioms edgeTrace_answers
#print axioms coveredTrace_polynomial

end SatLogWidth.MemoryTrace
