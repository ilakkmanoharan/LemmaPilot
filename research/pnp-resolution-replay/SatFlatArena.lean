import SatConcreteRAM

namespace SatLogWidth.FlatArena
open Encoded

inductive Event
  | read (address : Nat)
  | append (address : Nat) (bit : Bool)
  deriving DecidableEq, Repr

structure Arena where
  cells : Array Bool
  logRev : List Event

def empty : Arena := ⟨#[], []⟩

def appendBit (a : Arena) (bit : Bool) : Arena :=
  ⟨a.cells.push bit, .append a.cells.size bit :: a.logRev⟩

def readBit (a : Arena) (address : Nat) : Option Bool × Arena :=
  (a.cells[address]?, ⟨a.cells, .read address :: a.logRev⟩)

def appendBits : Bits → Arena → Arena
  | [], a => a
  | b :: bs, a => appendBits bs (appendBit a b)

theorem appendBits_cells (bits : Bits) (a : Arena) :
    (appendBits bits a).cells.toList = a.cells.toList ++ bits := by
  induction bits generalizing a with
  | nil => simp [appendBits]
  | cons b rest ih =>
    simp [appendBits, ih, appendBit, List.append_assoc]

theorem appendBits_events (bits : Bits) (a : Arena) :
    (appendBits bits a).logRev.length = a.logRev.length + bits.length := by
  induction bits generalizing a with
  | nil => simp [appendBits]
  | cons b rest ih =>
    simp only [appendBits, ih, appendBit, List.length_cons]
    omega

def readBits (start : Nat) : Nat → Arena → Bits × Arena
  | 0, a => ([], a)
  | len+1, a =>
    let (b, afterBit) := readBit a start
    let (bits, done) := readBits (start+1) len afterBit
    (b.getD false :: bits, done)

theorem readBits_cells (start len : Nat) (a : Arena) :
    (readBits start len a).2.cells = a.cells := by
  induction len generalizing start a with
  | zero => rfl
  | succ len ih => simp only [readBits, readBit, ih]

theorem readBits_events (start len : Nat) (a : Arena) :
    (readBits start len a).2.logRev.length = a.logRev.length + len := by
  induction len generalizing start a with
  | zero => simp [readBits]
  | succ len ih => simp only [readBits, readBit, ih, List.length_cons]; omega

theorem readBits_slice (start len : Nat) (a : Arena) (h : start+len ≤ a.cells.size) :
    (readBits start len a).1 = (a.cells.toList.drop start).take len := by
  induction len generalizing start a with
  | zero => simp [readBits]
  | succ len ih =>
    have hp : start < a.cells.size := by omega
    have hn : start+1+len ≤ a.cells.size := by omega
    change (a.cells[start]?.getD false :: (readBits (start+1) len
      ⟨a.cells, .read start :: a.logRev⟩).1) = _
    rw [ih (start+1) ⟨a.cells, .read start :: a.logRev⟩ hn]
    have head : (a.cells.toList.drop start).head? = a.cells[start]? := by
      rw [List.head?_drop, Array.getElem?_toList]
    have tail : (a.cells.toList.drop start).tail = a.cells.toList.drop (start+1) :=
      List.tail_drop
    cases he : a.cells.toList.drop start with
    | nil => simp [he] at head; omega
    | cons bit rest =>
      simp [he] at head tail
      rw [← tail, ← head]
      rfl

structure Region where
  base : Nat
  length : Nat
  deriving DecidableEq, Repr

def stage (bits : Bits) (a : Arena) : Region × Arena :=
  (⟨a.cells.size, bits.length⟩, appendBits bits a)

def fetch (r : Region) (a : Arena) : Bits × Arena := readBits r.base r.length a

theorem stage_fetch (bits : Bits) (a : Arena) :
    let (r, written) := stage bits a
    (fetch r written).1 = bits := by
  have hw := appendBits_cells bits a
  have hlen : (appendBits bits a).cells.size = a.cells.size + bits.length := by
    have h := congrArg List.length hw
    simpa using h
  change (readBits a.cells.size bits.length (appendBits bits a)).1 = bits
  rw [readBits_slice _ _ _ (by omega), hw]
  rw [← Array.length_toList (xs := a.cells), List.drop_append_length, List.take_length]

theorem stage_fetch_events (bits : Bits) (a : Arena) :
    let (r, written) := stage bits a
    (fetch r written).2.logRev.length = a.logRev.length+2*bits.length := by
  change (readBits a.cells.size bits.length (appendBits bits a)).2.logRev.length = _
  rw [readBits_events, appendBits_events]
  omega

/-- Packet data are stored as one contiguous canonical bit region. The
    structured reference value is reconstructed only at the boundary. -/
def packetRound (bits : Bits) : Option Packet × Arena :=
  let staged := stage bits empty
  let fetched := fetch staged.1 staged.2
  (ConcreteRAM.arrayDecode fetched.1, fetched.2)

theorem packetRound_eq (bits : Bits) : (packetRound bits).1 = decode bits := by
  change ConcreteRAM.arrayDecode (fetch (stage bits empty).1 (stage bits empty).2).1 = _
  rw [show (fetch (stage bits empty).1 (stage bits empty).2).1 = bits from stage_fetch bits empty]
  exact ConcreteRAM.arrayDecode_eq bits

theorem packetRound_events (bits : Bits) : (packetRound bits).2.logRev.length = 2*bits.length :=
  by simpa only [packetRound, stage, empty, List.length_nil, Nat.zero_add] using
    stage_fetch_events bits empty

/-- A row is now a list of literal bit cells in bag order. No assignment
    closure is stored in its descriptor. -/
def bitRows : Nat → List Bits
  | 0 => [[]]
  | w+1 => (bitRows w).flatMap (fun bits => [false :: bits, true :: bits])

def asAssignment : List Nat → Bits → Assignment
  | v :: bag, b :: bits => fun u => if u == v then b else asAssignment bag bits u
  | _, _ => fun _ => false

theorem bitRows_width (w : Nat) (row : Bits) (h : row ∈ bitRows w) : row.length = w := by
  induction w generalizing row with
  | zero => simpa [bitRows] using congrArg List.length (List.mem_singleton.mp h)
  | succ w ih =>
    obtain ⟨bits, hb, he⟩ := List.mem_flatMap.mp h
    have len := ih bits hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [len]

theorem bindRows_eq (bag : List Nat) : (bitRows bag.length).map (asAssignment bag) = rows bag := by
  induction bag with
  | nil => rfl
  | cons v bag ih =>
    simp only [List.length_cons, bitRows, rows, List.map_flatMap, ← ih, List.flatMap_map]
    rfl

theorem bitRows_count (w : Nat) : (bitRows w).length = 2^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    let bag := List.replicate (w+1) 0
    have h := congrArg List.length (bindRows_eq bag)
    simpa only [List.length_map, rows_length, List.length_replicate, bag] using h

def stageRows : List Bits → Arena → List Region × Arena
  | [], a => ([], a)
  | row :: rows, a =>
    let (r, next) := stage row a
    let (regions, done) := stageRows rows next
    (r :: regions, done)

def fetchRows : List Region → Arena → List Bits × Arena
  | [], a => ([], a)
  | r :: regions, a =>
    let (row, next) := fetch r a
    let (rows, done) := fetchRows regions next
    (row :: rows, done)

theorem stageRows_cells (rows : List Bits) (a : Arena) :
    (stageRows rows a).2.cells.toList = a.cells.toList ++ rows.flatten := by
  induction rows generalizing a with
  | nil => simp [stageRows]
  | cons row rows ih =>
    simp only [stageRows, stage, ih, appendBits_cells, List.flatten_cons, List.append_assoc]

theorem stageRows_cost (rows : List Bits) (a : Arena) :
    (stageRows rows a).2.logRev.length = a.logRev.length + (rows.map List.length).sum := by
  induction rows generalizing a with
  | nil => simp [stageRows]
  | cons row rows ih =>
    simp only [stageRows, stage, ih, appendBits_events, List.map_cons, List.sum_cons]
    omega

theorem fetchRows_cost (regions : List Region) (a : Arena) :
    (fetchRows regions a).2.logRev.length = a.logRev.length + (regions.map Region.length).sum := by
  induction regions generalizing a with
  | nil => simp [fetchRows]
  | cons r regions ih =>
    simp only [fetchRows, fetch, ih, readBits_events, List.map_cons, List.sum_cons]
    omega

theorem stageRows_region_lengths (rows : List Bits) (a : Arena) :
    (stageRows rows a).1.map Region.length = rows.map List.length := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rows ih => simp only [stageRows, stage, List.map_cons, ih]

theorem fetchRows_events (rows : List Bits) (a : Arena) :
    let (regions, arena) := stageRows rows a
    (fetchRows regions arena).2.logRev.length = a.logRev.length + 2*(rows.map List.length).sum := by
  change (fetchRows (stageRows rows a).1 (stageRows rows a).2).2.logRev.length = _
  rw [fetchRows_cost, stageRows_region_lengths, stageRows_cost]
  omega


private theorem fetchRows_same_cells (regions : List Region) (a b : Arena)
    (h : a.cells = b.cells) : (fetchRows regions a).1 = (fetchRows regions b).1 := by
  induction regions generalizing a b with
  | nil => rfl
  | cons r rs ih =>
    have readSame (start len : Nat) (a b : Arena) (h : a.cells = b.cells) :
        (readBits start len a).1 = (readBits start len b).1 := by
      induction len generalizing start a b with
      | zero => rfl
      | succ len ih =>
        simp only [readBits, readBit]
        rw [h]
        congr 1
        exact ih _ _ _ rfl
    simp only [fetchRows, fetch]
    rw [readSame _ _ _ _ h, ih]
    simpa only [readBits_cells] using h

theorem fetchRows_stage (rows : List Bits) (a : Arena) :
    (fetchRows (stageRows rows a).1 (stageRows rows a).2).1 = rows := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rows ih =>
    let afterHead := appendBits row a
    let packed := stageRows rows afterHead
    let region : Region := ⟨a.cells.size, row.length⟩
    have contents : packed.2.cells.toList = a.cells.toList ++ (row ++ rows.flatten) := by
      simp only [packed, afterHead, stageRows_cells, appendBits_cells, List.append_assoc]
    have capacity : a.cells.size+row.length ≤ packed.2.cells.size := by
      have h := congrArg List.length contents
      simp only [List.length_append, Array.length_toList] at h
      omega
    have first : (fetch region packed.2).1 = row := by
      change (readBits a.cells.size row.length packed.2).1 = row
      rw [readBits_slice _ _ _ capacity, contents, ← Array.length_toList (xs := a.cells),
        List.drop_append_length, List.take_append_length]
    change (fetch region packed.2).1 ::
      (fetchRows packed.1 (fetch region packed.2).2).1 = row :: rows
    rw [first, fetchRows_same_cells packed.1 (fetch region packed.2).2 packed.2]
    · exact congrArg (row :: ·) (ih afterHead)
    · exact readBits_cells _ _ _

structure PackedRows where
  regions : List Region
  arena : Arena

def pack (rs : List Bits) : PackedRows :=
  let staged := stageRows rs empty
  ⟨staged.1, staged.2⟩

def unpack (rs : PackedRows) : Bits × Arena :=
  let fetched := fetchRows rs.regions rs.arena
  (fetched.1.flatten, fetched.2)

/-- Fetch individual candidate rows through their descriptors. -/
def unpackRows (rs : PackedRows) : List Bits := (fetchRows rs.regions rs.arena).1

theorem unpack_pack (rs : List Bits) : unpackRows (pack rs) = rs :=
  fetchRows_stage rs empty

def keyRound (shared bag : List Nat) (bits : Bits) : Bits × Arena :=
  let staged := stage (shared.map (asAssignment bag bits)) empty
  fetch staged.1 staged.2

theorem keyRound_eq (shared bag : List Nat) (bits : Bits) :
    (keyRound shared bag bits).1 = shared.map (asAssignment bag bits) :=
  stage_fetch _ _

theorem keyRound_events (shared bag : List Nat) (bits : Bits) :
    (keyRound shared bag bits).2.logRev.length = 2*shared.length := by
  simpa only [keyRound, List.length_map, empty, List.length_nil, Nat.zero_add] using
    (stage_fetch_events (shared.map (asAssignment bag bits)) empty)

def flatTable : Tree → PackedRows
  | .empty => pack [[]]
  | .node b f l r =>
    let ls := (bag l).filter (fun v => b.contains v)
    let rs := (bag r).filter (fun v => b.contains v)
    let leftKeys := (unpackRows (flatTable l)).map (fun bits => (keyRound ls (bag l) bits).1)
    let rightKeys := (unpackRows (flatTable r)).map (fun bits => (keyRound rs (bag r) bits).1)
    let left := ConcreteRAM.directIndex ls.length leftKeys
    let right := ConcreteRAM.directIndex rs.length rightKeys
    let candidates := unpackRows (pack (bitRows b.length))
    pack (candidates.filter fun bits =>
      let a := asAssignment b bits
      readback f a && ConcreteRAM.load left (keyRound ls b bits).1 && ConcreteRAM.load right (keyRound rs b bits).1)

theorem flatTable_eq (t : Tree) :
    (unpackRows (flatTable t)).map (asAssignment (bag t)) = indexedTable t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    have kl := congrArg (List.map (fun a => ((bag l).filter (fun v => b.contains v)).map a)) il
    have kr := congrArg (List.map (fun a => ((bag r).filter (fun v => b.contains v)).map a)) ir
    simp only [List.map_map, Function.comp_def] at kl kr
    simp only [flatTable, indexedTable, unpack_pack, keyRound_eq]
    rw [kl, kr]
    simp only [ConcreteRAM.directIndex_spec]
    simp only [bag]
    rw [← bindRows_eq b]
    let ls := (bag l).filter (fun v => b.contains v)
    let rs := (bag r).filter (fun v => b.contains v)
    let keep : Assignment → Bool := fun a =>
      readback f a &&
        (BitTrie.build ((indexedTable l).map (fun q => ls.map q))).contains (ls.map a) &&
        (BitTrie.build ((indexedTable r).map (fun q => rs.map q))).contains (rs.map a)
    exact (List.filter_map (f := asAssignment b) (p := keep) (l := bitRows b.length)).symm

def flatRun (bits : Bits) (k : Nat) : Option Bool := do
  let p ← (packetRound bits).1
  if ConcreteRAM.arrayCheck p.cnf p.cert (limitedCap bits p k) then
    some (!(unpackRows (flatTable p.cert)).isEmpty)
  else none

theorem flatRun_eq (bits : Bits) (k : Nat) : flatRun bits k = Encoded.run bits k := by
  unfold flatRun Encoded.run
  rw [packetRound_eq]
  cases h : decode bits with
  | none => rfl
  | some p =>
    have ok := flatTable_eq p.cert
    simp only [ConcreteRAM.arrayCheck_eq, checkedIndexedSAT, Bind.bind, Option.bind]
    rw [← ok]
    simp


private theorem lengthSum_uniform (rs : List Bits) (w : Nat)
    (h : ∀ r ∈ rs, r.length = w) :
    (rs.map List.length).sum = rs.length*w := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head := h r (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp [head, tail, Nat.add_mul, Nat.add_comm]

theorem packed_row_events (rs : List Bits) (w : Nat)
    (h : ∀ r ∈ rs, r.length = w) :
    (fetchRows (pack rs).regions (pack rs).arena).2.logRev.length = 2*(rs.length*w) := by
  change (fetchRows (stageRows rs empty).1 (stageRows rs empty).2).2.logRev.length = _
  have e := fetchRows_events rs empty
  simpa only [empty, List.length_nil, Nat.zero_add, lengthSum_uniform rs w h] using e

theorem packed_row_cells (rs : List Bits) (w : Nat)
    (h : ∀ r ∈ rs, r.length = w) : (pack rs).arena.cells.size = rs.length*w := by
  have he := congrArg List.length (stageRows_cells rs empty)
  change (stageRows rs empty).2.cells.size = _
  simp only [Array.length_toList, empty, Array.toList_empty, List.nil_append,
    List.length_flatten] at he
  exact he.trans (lengthSum_uniform rs w h)

private theorem retained_width (t : Tree) (r : Bits) (h : r ∈ unpackRows (flatTable t)) :
    r.length = (bag t).length := by
  cases t with
  | empty => simp [flatTable, unpack_pack, bag] at h ⊢; simp [h]
  | node b f l r =>
    simp only [flatTable, unpack_pack, List.mem_filter] at h
    exact bitRows_width _ _ h.1

private theorem retained_count (t : Tree) : (unpackRows (flatTable t)).length ≤ 2^(bag t).length := by
  have h := congrArg List.length (flatTable_eq t)
  rw [List.length_map] at h
  rw [h, indexedTable_eq]
  exact table_length_le t

private theorem bag_le_width (t : Tree) : (bag t).length ≤ width t := by
  cases t with
  | empty => decide
  | node b f l r => exact Nat.le_max_left _ _

/-- Count the transferred bits logged by the arena wrappers. A retained
    table is written once and read once by the parent (or at the root).
    Both key projections are reserved for every candidate. -/
def rowKeyTransfers : Tree → Nat
  | .empty => 0
  | .node b f l r =>
    let candidates := (bitRows b.length).length
    let output := (unpackRows (flatTable (.node b f l r))).length
    let ls := ((bag l).filter (fun v => b.contains v)).length
    let rs := ((bag r).filter (fun v => b.contains v)).length
    rowKeyTransfers l + rowKeyTransfers r +
      2*(candidates+output)*b.length +
      2*((unpackRows (flatTable l)).length+candidates)*ls +
      2*((unpackRows (flatTable r)).length+candidates)*rs

theorem rowKeyTransfers_le (t : Tree) (w : Nat) (h : width t ≤ w) :
    rowKeyTransfers t ≤ nodes t * (12*(2^w*w)) := by
  let B := 2^w
  change _ ≤ nodes t * (12*(B*w))
  induction t with
  | empty => simp [rowKeyTransfers, nodes]
  | node b f l r il ir =>
    simp only [width, Nat.max_le] at h
    have cb : (bitRows b.length).length ≤ B := by
      rw [bitRows_count]
      exact Nat.pow_le_pow_right (by decide) h.1
    have ob : (unpackRows (flatTable (.node b f l r))).length ≤ B :=
      Nat.le_trans (retained_count _) (Nat.pow_le_pow_right (by decide) h.1)
    have lb : (unpackRows (flatTable l)).length ≤ B :=
      Nat.le_trans (retained_count _) (Nat.pow_le_pow_right (by decide)
        (Nat.le_trans (bag_le_width _) h.2.1))
    have rb : (unpackRows (flatTable r)).length ≤ B :=
      Nat.le_trans (retained_count _) (Nat.pow_le_pow_right (by decide)
        (Nat.le_trans (bag_le_width _) h.2.2))
    have lw := Nat.le_trans (List.length_filter_le (fun v => b.contains v) (bag l))
      (Nat.le_trans (bag_le_width _) h.2.1)
    have rw' := Nat.le_trans (List.length_filter_le (fun v => b.contains v) (bag r))
      (Nat.le_trans (bag_le_width _) h.2.2)
    have first := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add cb ob)) h.1
    have second := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add lb cb)) lw
    have third := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add rb cb)) rw'
    have sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (il h.2.1) (ir h.2.2)) first) second
    have all := Nat.add_le_add sum third
    simp only [rowKeyTransfers, nodes, Nat.add_mul, Nat.one_mul] at all ⊢
    have unit : 2*(B+B)*w = 4*(B*w) := by
      rw [show 2*(B+B) = 4*B by omega, Nat.mul_assoc]
    rw [unit] at all
    omega

#print axioms packetRound_eq
#print axioms flatTable_eq
#print axioms flatRun_eq
#print axioms packed_row_events
#print axioms rowKeyTransfers_le


def packedLog (rows : List Bits) : List Event :=
  (fetchRows (pack rows).regions (pack rows).arena).2.logRev.reverse

def keyLog (shared bag : List Nat) (rows : List Bits) : List Event :=
  rows.flatMap (fun row => (keyRound shared bag row).2.logRev.reverse)

private theorem packedLog_length (rows : List Bits) (w : Nat)
    (h : ∀ r ∈ rows, r.length = w) : (packedLog rows).length = 2*(rows.length*w) := by
  simpa only [packedLog, List.length_reverse] using packed_row_events rows w h

private theorem keyLog_length (shared bag : List Nat) (rows : List Bits) :
    (keyLog shared bag rows).length = 2*(rows.length*shared.length) := by
  induction rows with
  | nil => simp [keyLog]
  | cons r rs ih =>
    simp only [keyLog, List.flatMap_cons, List.length_append, List.length_reverse,
      keyRound_events, List.length_cons, Nat.add_mul] at ih ⊢
    rw [ih, Nat.mul_add, Nat.one_mul]
    omega

/-- A scheduled trace of the actual arena transfers. Both key reads for
    each candidate are present, even when a Boolean test will short-circuit.
    Every component log names a separate local arena. -/
def scheduledLog : Tree → List Event
  | .empty => []
  | .node b f l r =>
    let ls := (bag l).filter (fun v => b.contains v)
    let rs := (bag r).filter (fun v => b.contains v)
    let candidates := bitRows b.length
    scheduledLog l ++ scheduledLog r ++
      packedLog candidates ++ packedLog (unpackRows (flatTable (.node b f l r))) ++
      keyLog ls (bag l) (unpackRows (flatTable l)) ++ keyLog ls b candidates ++
      keyLog rs (bag r) (unpackRows (flatTable r)) ++ keyLog rs b candidates

theorem scheduledLog_length (t : Tree) : (scheduledLog t).length = rowKeyTransfers t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    simp only [scheduledLog, rowKeyTransfers, List.length_append, il, ir,
      keyLog_length]
    rw [packedLog_length _ b.length (bitRows_width b.length)]
    rw [packedLog_length _ b.length (retained_width (.node b f l r))]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

private theorem nodes_le_cells (t : Tree) : nodes t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [nodes, treeCells]; omega

private theorem width_le_cells (t : Tree) : width t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [width, treeCells, Nat.max_le]; omega

theorem scheduled_log_bit_charge (t : Tree) (n k c : Nat)
    (hn : treeCells t ≤ n) (hw : width t ≤ k*(n+1).log2) :
    (scheduledLog t).length * (c*(n+1)^2) ≤ 12*c*(n+1)^(k+4) := by
  have hb : 2^width t ≤ (n+1)^k := by
    calc
      _ ≤ 2^(k*(n+1).log2) := Nat.pow_le_pow_right (by decide) hw
      _ = (2^(n+1).log2)^k := by rw [Nat.mul_comm k, Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have ht := Nat.le_trans (nodes_le_cells t) hn
  have hwidth := Nat.le_trans (width_le_cells t) hn
  rw [scheduledLog_length]
  calc
    _ ≤ (nodes t * (12*(2^width t*width t))) * (c*(n+1)^2) :=
      Nat.mul_le_mul_right _ (rowKeyTransfers_le t (width t) (Nat.le_refl _))
    _ ≤ ((n+1) * (12*((n+1)^k*(n+1))))*(c*(n+1)^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb (by omega))))
    _ = _ := by
      rw [show k+4 = k+2+1+1 by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      ac_rfl

#print axioms scheduledLog_length
#print axioms scheduled_log_bit_charge


/-- The finite-array ledger plus the scheduled costs of the additional
    arena transfers. The per-event charge includes bounded-width addressing
    in the model; this does not instrument host control or Array copying. -/
def flatPacketWork (bits : Bits) (k c : Nat) : Nat :=
  let n := bits.length
  ConcreteRAM.finitePacketWork bits k c +
    (packetRound bits).2.logRev.length*(c*(n+1)^2) +
    match decode bits with
    | none => 0
    | some p =>
      if ConcreteRAM.arrayCheck p.cnf p.cert (limitedCap bits p k) then
        (scheduledLog p.cert).length*(c*(n+1)^2)
      else 0

theorem flat_packet_bound (bits : Bits) (k c : Nat) :
    flatPacketWork bits k c ≤ 71*c*(bits.length+1)^(k+4) := by
  let n := bits.length
  let D := (n+1)^(k+4)
  have base := ConcreteRAM.finite_packet_bound bits k c
  have stage : (packetRound bits).2.logRev.length * (c*(n+1)^2) ≤ 2*c*D := by
    rw [packetRound_events]
    change (2*n)*(c*(n+1)^2) ≤ _
    have hp : (n+1)^3 ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      _ ≤ (2*(n+1))*(c*(n+1)^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2*c*(n+1)^3 := by
        rw [show 3 = 2+1 by decide, Nat.pow_add, Nat.pow_one]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have total : 57*c*D + 2*c*D + 12*c*D = 71*c*D := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  unfold flatPacketWork
  cases hd : decode bits with
  | none =>
    have h := Nat.add_le_add base stage
    have larger : 57*c*D+2*c*D ≤ 71*c*D :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)
    simpa using Nat.le_trans h larger
  | some p =>
    have enc := congrArg List.length (decode_canonical bits p hd)
    simp only [encode, List.length_append] at enc
    have ht : treeCells p.cert ≤ n := by
      have h := treeBits_ge p.cert
      omega
    have indexed :
        (if ConcreteRAM.arrayCheck p.cnf p.cert (limitedCap bits p k) then
            (scheduledLog p.cert).length*(c*(n+1)^2) else 0) ≤ 12*c*D := by
      split
      next ok =>
        rw [ConcreteRAM.arrayCheck_eq] at ok
        have w := ((checkDecomposition_spec _ _ _).mp ok).2.2
        exact scheduled_log_bit_charge _ n k c ht
          (Nat.le_trans w (Nat.min_le_right _ _))
      next _ => exact Nat.zero_le _
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add base stage) indexed) (Nat.le_of_eq total)

#print axioms flat_packet_bound

end SatLogWidth.FlatArena
