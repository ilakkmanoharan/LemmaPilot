import SatUnifiedRAM

namespace SatLogWidth.InterpretedFrontend
open Encoded UnifiedRAM

structure ParseResult (α : Type) where
  value : Option α
  pos : Nat
  trace : List Event

abbrev Reader (α : Type) := Nat → ParseResult α

def pureR (value : α) : Reader α := fun pos => ⟨some value, pos, []⟩
def reject : Reader α := fun pos => ⟨none, pos, []⟩

def bindR (parser : Reader α) (next : α → Reader β) : Reader β := fun pos =>
  let prior := parser pos
  match prior.value with
  | none => ⟨none, prior.pos, prior.trace⟩
  | some a =>
    let after := next a prior.pos
    ⟨after.value, after.pos, prior.trace ++ after.trace⟩

def readR (tape : Array Bool) : Reader Bool := fun pos =>
  let done := execute [.inputRead pos] ⟨#[], tape, [], 0, #[]⟩
  let stack := done.1.stack
  if stack.tail.headD false then ⟨some (stack.headD false), pos+1, done.2⟩
  else ⟨none, pos, done.2⟩

theorem readR_eq (tape : Array Bool) (pos : Nat) :
    readR tape pos =
      match tape[pos]? with
      | none => ⟨none, pos, [.indexRead pos]⟩
      | some b => ⟨some b, pos+1, [.indexRead pos]⟩ := by
  cases h : tape[pos]? <;> simp [readR, execute, step, h]

/-- In successful parsing, each event reads and consumes exactly one bit.
    Rejection can spend one additional event testing end of input. -/
def ReadBound (tape : Array Bool) (reader : Reader α) : Prop :=
  ∀ start, start ≤ tape.size →
    let r := reader start
    start ≤ r.pos ∧ r.pos ≤ tape.size ∧
      if r.value.isSome then r.trace.length = r.pos-start
      else r.trace.length ≤ r.pos-start+1

theorem readR_bound (tape : Array Bool) : ReadBound tape (readR tape) := by
  intro start hs
  rw [readR_eq]
  cases h : tape[start]? with
  | none => simp [hs]
  | some b =>
    have hi : start < tape.size := Array.getElem?_eq_some_iff.mp h |>.1
    simp only [Option.isSome_some, if_true, List.length_cons, List.length_nil]
    omega

theorem pure_bound (tape : Array Bool) (value : α) : ReadBound tape (pureR value) := by
  intro start h
  simp [pureR, h]

theorem reject_bound (tape : Array Bool) : ReadBound tape (reject : Reader α) := by
  intro start h
  simp [reject, h]

theorem bind_bound (tape : Array Bool) (p : Reader α) (f : α → Reader β)
    (hp : ReadBound tape p) (hf : ∀ a, ReadBound tape (f a)) :
    ReadBound tape (bindR p f) := by
  intro start hs
  have first := hp start hs
  cases h : (p start).value with
  | none => simpa [bindR, h] using first
  | some a =>
    have second := hf a (p start).pos first.2.1
    simp [h] at first
    simp only [bindR, h, List.length_append]
    cases h2 : (f a (p start).pos).value <;>
      simp [h2] at second ⊢
    all_goals obtain ⟨lo, hi, count⟩ := second
    all_goals obtain ⟨lo₁, hi₁, count₁⟩ := first
    all_goals exact ⟨by omega, hi, by omega⟩

def readNumeral (tape : Array Bool) : Nat → Reader Nat
  | 0 => reject
  | fuel+1 => bindR (readR tape) fun tag =>
    if tag then bindR (readR tape) fun digit =>
      bindR (readNumeral tape fuel) fun rest =>
        pureR ((if digit then 1 else 0)+2*rest)
    else pureR 0

theorem readNumeral_bound (tape : Array Bool) (fuel : Nat) :
    ReadBound tape (readNumeral tape fuel) := by
  induction fuel with
  | zero => exact reject_bound _
  | succ fuel ih =>
    apply bind_bound _ _ _ (readR_bound _)
    intro tag
    cases tag
    · exact pure_bound _ _
    · exact bind_bound _ _ _ (readR_bound _) (fun bit =>
        bind_bound _ _ _ ih (fun _ => pure_bound _ _))

def erase (r : ParseResult α) : Option (α × Nat) :=
  r.value.map (fun value => (value, r.pos))

theorem erase_bind (p : Reader α) (f : α → Reader β) (pos : Nat) :
    erase (bindR p f pos) = (do let r ← erase (p pos); erase (f r.1 r.2)) := by
  cases h : (p pos).value <;> simp [erase, bindR, h, Bind.bind, Option.bind]

theorem erase_read (tape : Array Bool) (pos : Nat) :
    erase (readR tape pos) = (tape[pos]?).map (fun b => (b,pos+1)) := by
  rw [readR_eq]
  cases tape[pos]? <;> rfl

theorem readNumeral_eq (tape : Array Bool) (fuel pos : Nat) :
    erase (readNumeral tape fuel pos) = ConcreteRAM.cursorNat tape fuel pos := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ fuel ih =>
    simp only [readNumeral, erase_bind, erase_read, ConcreteRAM.cursorNat]
    cases h : tape[pos]? with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        simp only [Bind.bind, Option.bind, Option.map_some, if_true]
        cases h' : tape[pos+1]? with
        | none => simp [erase_bind, erase_read, h', Bind.bind, Option.bind]
        | some digit =>
          simp only [erase_bind, erase_read, h', Bind.bind, Option.bind, Option.map_some, ih]
          cases ConcreteRAM.cursorNat tape fuel (pos+1+1) with
          | none => rfl
          | some val => cases val; rfl


def readLiteral (tape : Array Bool) : Reader (Nat × Bool) :=
  bindR (readR tape) fun sign => bindR (readNumeral tape tape.size) fun v => pureR (v, sign)

theorem readLiteral_eq (tape : Array Bool) (pos : Nat) :
    erase (readLiteral tape pos) = ConcreteRAM.cursorLit tape pos := by
  simp only [readLiteral, erase_bind, erase_read, ConcreteRAM.cursorLit]
  cases h : tape[pos]? with
  | none => rfl
  | some sign =>
    simp only [Bind.bind, Option.bind, Option.map_some, readNumeral_eq]
    cases ConcreteRAM.cursorNat tape tape.size (pos+1) with
    | none => rfl
    | some pair => cases pair; rfl

theorem readLiteral_bound (tape : Array Bool) : ReadBound tape (readLiteral tape) :=
  bind_bound _ _ _ (readR_bound _) (fun _ =>
    bind_bound _ _ _ (readNumeral_bound _ _) (fun _ => pure_bound _ _))

def readList (tape : Array Bool) (item : Reader α) : Nat → Reader (List α)
  | 0 => bindR (readR tape) fun b => if b then reject else pureR []
  | fuel+1 => bindR (readR tape) fun b =>
      if b then bindR item fun x =>
        bindR (readList tape item fuel) fun xs => pureR (x :: xs)
      else pureR []

theorem readList_bound (tape : Array Bool) (item : Reader α)
    (h : ReadBound tape item) (fuel : Nat) : ReadBound tape (readList tape item fuel) := by
  induction fuel with
  | zero =>
    apply bind_bound _ _ _ (readR_bound _)
    intro b
    cases b
    · exact pure_bound _ _
    · exact reject_bound _
  | succ fuel ih =>
    apply bind_bound _ _ _ (readR_bound _)
    intro b
    cases b
    · exact pure_bound _ _
    · exact bind_bound _ _ _ h (fun _ => bind_bound _ _ _ ih (fun _ => pure_bound _ _))

theorem readList_eq (tape : Array Bool) (item : Reader α)
    (spec : ConcreteRAM.CursorParser α) (hs : ∀ pos, erase (item pos) = spec pos)
    (fuel pos : Nat) :
    erase (readList tape item fuel pos) = ConcreteRAM.cursorList tape spec fuel pos := by
  induction fuel generalizing pos with
  | zero =>
    simp only [readList, erase_bind, erase_read, ConcreteRAM.cursorList]
    cases h : tape[pos]? with
    | none => rfl
    | some b => cases b <;> rfl
  | succ fuel ih =>
    simp only [readList, erase_bind, erase_read, ConcreteRAM.cursorList]
    cases h : tape[pos]? with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        simp only [Bind.bind, Option.bind, Option.map_some, if_true, erase_bind, hs]
        cases spec (pos+1) with
        | none => rfl
        | some pair =>
          obtain ⟨x, afterItem⟩ := pair
          simp only [ih]
          cases ConcreteRAM.cursorList tape spec fuel afterItem with
          | none => rfl
          | some pair => cases pair; rfl

def readCNF (tape : Array Bool) : Reader CNF :=
  readList tape (readList tape (readLiteral tape) tape.size) tape.size

theorem readCNF_eq (tape : Array Bool) (pos : Nat) :
    erase (readCNF tape pos) = ConcreteRAM.cursorCNF tape pos :=
  readList_eq tape _ _ (fun p => readList_eq tape _ _ (readLiteral_eq tape) _ p) _ pos

theorem readCNF_bound (tape : Array Bool) : ReadBound tape (readCNF tape) :=
  readList_bound tape _ (readList_bound tape _ (readLiteral_bound tape) _) _

def readTree (tape : Array Bool) : Nat → Reader Tree
  | 0 => bindR (readR tape) fun b => if b then reject else pureR .empty
  | fuel+1 => bindR (readR tape) fun tag =>
    if tag then
      bindR (readList tape (readNumeral tape tape.size) tape.size) fun b =>
      bindR (readCNF tape) fun f =>
      bindR (readTree tape fuel) fun l =>
      bindR (readTree tape fuel) fun r => pureR (.node b f l r)
    else pureR .empty

theorem readTree_bound (tape : Array Bool) (fuel : Nat) :
    ReadBound tape (readTree tape fuel) := by
  induction fuel with
  | zero =>
    apply bind_bound _ _ _ (readR_bound _)
    intro b
    cases b
    · exact pure_bound _ _
    · exact reject_bound _
  | succ fuel ih =>
    apply bind_bound _ _ _ (readR_bound _)
    intro tag
    cases tag
    · exact pure_bound _ _
    · exact bind_bound _ _ _ (readList_bound _ _ (readNumeral_bound _ _) _) (fun _ =>
        bind_bound _ _ _ (readCNF_bound _) (fun _ =>
        bind_bound _ _ _ ih (fun _ => bind_bound _ _ _ ih (fun _ => pure_bound _ _))))

theorem readTree_eq (tape : Array Bool) (fuel pos : Nat) :
    erase (readTree tape fuel pos) = ConcreteRAM.cursorTree tape fuel pos := by
  induction fuel generalizing pos with
  | zero =>
    simp only [readTree, erase_bind, erase_read, ConcreteRAM.cursorTree]
    cases h : tape[pos]? with
    | none => rfl
    | some tag => cases tag <;> rfl
  | succ fuel ih =>
    simp only [readTree, erase_bind, erase_read, ConcreteRAM.cursorTree]
    cases h : tape[pos]? with
    | none => rfl
    | some tag =>
      cases tag with
      | false => rfl
      | true =>
        simp only [Bind.bind, Option.bind, Option.map_some, if_true, erase_bind,
          readList_eq tape _ _ (readNumeral_eq tape tape.size)]
        cases ConcreteRAM.cursorList tape (ConcreteRAM.cursorNat tape tape.size)
          tape.size (pos+1) with
        | none => rfl
        | some bag =>
          obtain ⟨b, afterBag⟩ := bag
          simp only [readCNF_eq]
          cases ConcreteRAM.cursorCNF tape afterBag with
          | none => rfl
          | some cnf =>
            obtain ⟨f, afterCNF⟩ := cnf
            simp only [ih]
            cases ConcreteRAM.cursorTree tape fuel afterCNF with
            | none => rfl
            | some left =>
              obtain ⟨l, afterLeft⟩ := left
    
              cases ConcreteRAM.cursorTree tape fuel afterLeft with
              | none => rfl
              | some right => cases right; rfl

def readPacket (tape : Array Bool) : Reader Packet :=
  bindR (readNumeral tape tape.size) fun cap =>
    bindR (readCNF tape) fun f =>
      bindR (readTree tape tape.size) fun t => pureR ⟨cap, f, t⟩

theorem readPacket_bound (tape : Array Bool) (start : Nat) (h : start ≤ tape.size) :
    (readPacket tape start).trace.length ≤ tape.size-start+1 := by
  have valid : ReadBound tape (readPacket tape) :=
    bind_bound _ _ _ (readNumeral_bound _ _) (fun _ =>
      bind_bound _ _ _ (readCNF_bound _) (fun _ =>
        bind_bound _ _ _ (readTree_bound _ _) (fun _ => pure_bound _ _)))
  obtain ⟨lo, hi, count⟩ := valid start h
  split at count <;> omega

theorem readPacket_eq (tape : Array Bool) :
    erase (readPacket tape 0) = ConcreteRAM.packetBody tape := by
  simp only [readPacket, erase_bind, readNumeral_eq, ConcreteRAM.packetBody]
  cases ConcreteRAM.cursorNat tape tape.size 0 with
  | none => rfl
  | some cap =>
    obtain ⟨cap, afterCap⟩ := cap
    simp only [Bind.bind, Option.bind, readCNF_eq]
    cases ConcreteRAM.cursorCNF tape afterCap with
    | none => rfl
    | some cnf =>
      obtain ⟨f, afterCNF⟩ := cnf
      simp only [readTree_eq]
      cases ConcreteRAM.cursorTree tape tape.size afterCNF with
      | none => rfl
      | some t => cases t; rfl

def interpretedDecode (bits : Bits) : Option Packet := do
  let (p, pos) ← erase (readPacket bits.toArray 0)
  if bits.toArray[pos]?.isNone && encode p == bits then some p else none

theorem interpretedDecode_eq (bits : Bits) : interpretedDecode bits = decode bits := by
  unfold interpretedDecode
  rw [readPacket_eq]
  exact ConcreteRAM.arrayDecode_eq bits


/-- Append already lowered words to the RAM instruction area. The source
    compiler still constructs the list; allocation of words is interpreted. -/
def emitCode (program : List Instr) : State × List Event :=
  execute (program.map Instr.emit) initial

private theorem emitCode_from (program : List Instr) (s : State) :
    (execute (program.map Instr.emit) s).1.code.toList = s.code.toList ++ program ∧
      (execute (program.map Instr.emit) s).2.length = program.length := by
  induction program generalizing s with
  | nil => simp [execute]
  | cons op ops ih =>
    have next := ih {s with code := s.code.push op}
    simp only [List.map_cons, execute, step, List.length_append, List.length_cons, List.length_nil]
    constructor
    · simpa [List.append_assoc] using next.1
    · omega

theorem emitCode_eq (program : List Instr) : (emitCode program).1.code.toList = program := by
  simpa [emitCode, initial] using (emitCode_from program initial).1

theorem emitCode_events (program : List Instr) : (emitCode program).2.length = program.length :=
  (emitCode_from program initial).2

def executeChecker (f : CNF) (t : Tree) (cap : Nat) : Bool :=
  (flatChecker (emitCode (checkerCode f t cap)).1.code.toList).1

theorem executeChecker_eq (f : CNF) (t : Tree) (cap : Nat) :
    executeChecker f t cap = checkDecomposition f t cap := by
  simp only [executeChecker, emitCode_eq, checkerCode_correct]

private theorem copy_eq (aa : List Nat) (s : State) :
    (execute (aa.map Instr.copyIndex) s).1.data.toList =
      s.data.toList ++ aa.map (fun i => if s.index[i]?.getD false then 1 else 0) ∧
      (execute (aa.map Instr.copyIndex) s).2.length = 2*aa.length := by
  induction aa generalizing s with
  | nil => simp [execute]
  | cons a aa ih =>
    have next := ih {s with data := s.data.push (if s.index[a]?.getD false then 1 else 0)}
    simp only [List.map_cons, execute, step, List.length_append, List.length_cons, List.length_nil]
    constructor
    · simpa [List.append_assoc] using next.1
    · omega

private theorem read_all (xs : Bits) :
    (List.range xs.length).map (fun i => xs[i]?.getD false) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def]
    change x :: (List.range xs.length).map (fun i => xs[i]?.getD false) = x :: xs
    rw [ih]

def extendRow (bit : Bool) (tail : Bits) : Bits × List Event :=
  let result := execute (.bufferBit bit :: (List.range tail.length).map Instr.copyIndex)
    ⟨#[], tail.toArray, [], 0, #[]⟩
  (result.1.data.toList.map (· == 1), result.2)

theorem extendRow_eq (bit : Bool) (tail : Bits) :
    (extendRow bit tail).1 = bit :: tail := by
  have h := (copy_eq (List.range tail.length)
    ⟨#[].push (if bit then 1 else 0), tail.toArray, [], 0, #[]⟩).1
  simp only [extendRow, execute, step, h, Array.toList_push, List.nil_append, List.singleton_append,
    List.map_cons, List.map_map, Function.comp_def, List.getElem?_toArray]
  have eq (b : Bool) : ((if b then (1 : Nat) else 0) == 1) = b := by cases b <;> rfl
  simp only [eq, read_all]

theorem extendRow_events (bit : Bool) (tail : Bits) :
    (extendRow bit tail).2.length = 1+2*tail.length := by
  have h := (copy_eq (List.range tail.length)
    ⟨#[].push (if bit then 1 else 0), tail.toArray, [], 0, #[]⟩).2
  simp only [extendRow, execute, step, List.length_append, List.length_cons, List.length_nil]
  rw [h, List.length_range]

def emittedRows : Nat → List Bits
  | 0 => [[]]
  | w+1 => (emittedRows w).flatMap fun b => [(extendRow false b).1, (extendRow true b).1]

theorem emittedRows_eq (w : Nat) : emittedRows w = FlatArena.bitRows w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [emittedRows, ih, extendRow_eq, FlatArena.bitRows]

def rowEvents : Nat → List Event
  | 0 => []
  | w+1 => rowEvents w ++ (emittedRows w).flatMap (fun bits =>
      (extendRow false bits).2 ++ (extendRow true bits).2)

private theorem flatMap_uniform (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, head, tail, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem rowEvents_bound (w : Nat) : (rowEvents w).length ≤ 4*w*2^w := by
  induction w with
  | zero => simp [rowEvents]
  | succ w ih =>
    have transfers : ((emittedRows w).flatMap (fun bits =>
        (extendRow false bits).2 ++ (extendRow true bits).2)).length =
        2^w*(2+4*w) := by
      rw [flatMap_uniform _ _ (2+4*w), emittedRows_eq, FlatArena.bitRows_count]
      intro x hx
      have hw := FlatArena.bitRows_width w x (by simpa only [emittedRows_eq] using hx)
      simp only [List.length_append, extendRow_events, hw]
      omega
    simp only [rowEvents, List.length_append, transfers, Nat.pow_succ, Nat.add_mul, Nat.mul_add,
      Nat.mul_assoc, Nat.mul_one] at *
    have h₁ : 2^w * (4*w) = 4*(w*2^w) := by ac_rfl
    have h₂ : w * (2^w*2) = 2*(w*2^w) := by ac_rfl
    rw [h₁, h₂]
    omega


def locate (v : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if v == x then some 0 else (locate v xs).map Nat.succ

def keyInstruction (bag : List Nat) (v : Nat) : Instr :=
  match locate v bag with
  | none => .push false
  | some pos => .indexRead pos

def bitAt (bits : Bits) (bag : List Nat) (v : Nat) : Bool :=
  match locate v bag with
  | none => false
  | some pos => bits[pos]?.getD false

theorem bitAt_eq (bits : Bits) (bag : List Nat) (v : Nat) :
    bitAt bits bag v = FlatArena.asAssignment bag bits v := by
  induction bag generalizing bits with
  | nil => cases bits <;> rfl
  | cons x xs ih =>
    cases bits with
    | nil =>
      simp only [bitAt, FlatArena.asAssignment]
      cases locate v (x :: xs) <;> rfl
    | cons b rest =>
      by_cases h : v = x
      · simp [bitAt, locate, FlatArena.asAssignment, h]
      · simp only [bitAt, locate, FlatArena.asAssignment, beq_iff_eq, h, if_false]
        rw [← ih rest]
        cases he : locate v xs <;> simp [bitAt, he]

theorem keyProgram_correct (shared bag : List Nat) (bits : Bits) (s : State)
    (h : s.index = bits.toArray) :
    (execute (shared.map (keyInstruction bag)) s).1.stack =
      (shared.map (FlatArena.asAssignment bag bits)).reverse ++ s.stack ∧
    (execute (shared.map (keyInstruction bag)) s).2.length = shared.length := by
  induction shared generalizing s with
  | nil => simp [execute]
  | cons v rest ih =>
    have first : (step s (keyInstruction bag v)).1.stack = bitAt bits bag v :: s.stack ∧
        (step s (keyInstruction bag v)).1.index = s.index ∧
        (step s (keyInstruction bag v)).2.length = 1 := by
      unfold keyInstruction bitAt
      cases locate v bag <;> simp [step, h]
    have next := ih (step s (keyInstruction bag v)).1 (first.2.1.trans h)
    simp only [List.map_cons, execute, List.length_append, next.1, next.2, first.1, first.2.2,
      bitAt_eq, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    simp [Nat.add_comm]

def interpretedKey (shared bag : List Nat) (bits : Bits) : Bits :=
  (execute (shared.map (keyInstruction bag)) ⟨#[], bits.toArray, [], 0, #[]⟩).1.stack.reverse

theorem interpretedKey_eq (shared bag : List Nat) (bits : Bits) :
    interpretedKey shared bag bits = shared.map (FlatArena.asAssignment bag bits) := by
  simp only [interpretedKey, (keyProgram_correct _ _ _ _ rfl).1, List.append_nil,
    List.reverse_reverse]

def interpretedTable : Tree → List Bits
  | .empty => [[]]
  | .node b f l r =>
    let ls := (bag l).filter (fun v => b.contains v)
    let rs := (bag r).filter (fun v => b.contains v)
    let left := indexHeap ls ((interpretedTable l).map (interpretedKey ls (bag l)))
    let right := indexHeap rs ((interpretedTable r).map (interpretedKey rs (bag r)))
    (emittedRows b.length).filter (fun bits =>
      readback f (FlatArena.asAssignment b bits) &&
        lookup left (interpretedKey ls b bits) && lookup right (interpretedKey rs b bits))

theorem interpretedTable_eq (t : Tree) :
    interpretedTable t = FlatArena.unpackRows (FlatArena.flatTable t) := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    have keys (shared bag : List Nat) : interpretedKey shared bag =
        (fun bits => shared.map (FlatArena.asAssignment bag bits)) :=
      funext (interpretedKey_eq shared bag)
    simp only [interpretedTable, FlatArena.flatTable, FlatArena.unpack_pack, il, ir,
      emittedRows_eq, indexHeap_eq, lookup_eq, keys, FlatArena.keyRound_eq]

def interpretedRun (bits : Bits) (k : Nat) : Option Bool := do
  let p ← interpretedDecode bits
  if executeChecker p.cnf p.cert (limitedCap bits p k) then
    some (! (interpretedTable p.cert).isEmpty)
  else none

theorem interpretedRun_eq (bits : Bits) (k : Nat) : interpretedRun bits k = Encoded.run bits k := by
  rw [← FlatArena.flatRun_eq]
  simp only [interpretedRun, interpretedDecode_eq, executeChecker_eq, interpretedTable_eq,
    FlatArena.flatRun, FlatArena.packetRound_eq, ConcreteRAM.arrayCheck_eq]

#print axioms readPacket_bound
#print axioms interpretedDecode_eq
#print axioms rowEvents_bound
#print axioms interpretedRun_eq


def keyedEvents (shared bag : List Nat) (rs : List Bits) : List Event :=
  rs.flatMap (fun bits => (execute (shared.map (keyInstruction bag))
    ⟨#[], bits.toArray, [], 0, #[]⟩).2)

theorem keyedEvents_length (shared bag : List Nat) (rs : List Bits) :
    (keyedEvents shared bag rs).length = rs.length*shared.length := by
  apply flatMap_uniform
  intro bits _
  exact (keyProgram_correct _ _ _ _ rfl).2

/-- Scheduled row/key events include both projected keys for every candidate,
    even if a local check could stop before the second lookup. -/
def prepEvents : Tree → List Event
  | .empty => []
  | .node b _ l r =>
    let ls := (bag l).filter (fun v => b.contains v)
    let rs := (bag r).filter (fun v => b.contains v)
    let candidates := emittedRows b.length
    prepEvents l ++ prepEvents r ++ rowEvents b.length ++
      keyedEvents ls (bag l) (interpretedTable l) ++ keyedEvents ls b candidates ++
      keyedEvents rs (bag r) (interpretedTable r) ++ keyedEvents rs b candidates

private theorem bag_le (t : Tree) : (bag t).length ≤ width t := by
  cases t with
  | empty => decide
  | node b f l r => exact Nat.le_max_left _ _

private theorem interpretedRows_le (t : Tree) : (interpretedTable t).length ≤ 2^(bag t).length := by
  have h := congrArg List.length (FlatArena.flatTable_eq t)
  rw [List.length_map] at h
  rw [interpretedTable_eq, h, indexedTable_eq]
  exact table_length_le t

theorem prepEvents_le (t : Tree) (w : Nat) (hw : width t ≤ w) :
    (prepEvents t).length ≤ nodes t * (8*(w*2^w)) := by
  induction t with
  | empty => simp [prepEvents]
  | node b f l r il ir =>
    simp only [width, Nat.max_le] at hw
    have hb : 2^b.length ≤ 2^w := Nat.pow_le_pow_right (by decide) hw.1
    have hl : (interpretedTable l).length ≤ 2^w :=
      Nat.le_trans (interpretedRows_le l)
        (Nat.pow_le_pow_right (by decide) (Nat.le_trans (bag_le l) hw.2.1))
    have hr : (interpretedTable r).length ≤ 2^w :=
      Nat.le_trans (interpretedRows_le r)
        (Nat.pow_le_pow_right (by decide) (Nat.le_trans (bag_le r) hw.2.2))
    have ls : ((bag l).filter (fun v => b.contains v)).length ≤ w :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (bag_le l) hw.2.1)
    have rs : ((bag r).filter (fun v => b.contains v)).length ≤ w :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (bag_le r) hw.2.2)
    have row := Nat.le_trans (by rw [← Nat.mul_assoc]; exact rowEvents_bound b.length : (rowEvents b.length).length ≤ 4*(b.length*2^b.length))
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hw.1 hb))
    have left := Nat.mul_le_mul hl ls
    have leftCandidate := Nat.mul_le_mul hb ls
    have right := Nat.mul_le_mul hr rs
    have rightCandidate := Nat.mul_le_mul hb rs
    have a := il hw.2.1
    have c := ir hw.2.2
    simp only [prepEvents, List.length_append, keyedEvents_length, emittedRows_eq,
      FlatArena.bitRows_count, nodes, Nat.add_mul, Nat.one_mul]
    have swap : 2^w*w = w*2^w := Nat.mul_comm _ _
    rw [swap] at left leftCandidate right rightCandidate
    omega

private theorem nodes_le_cells (t : Tree) : nodes t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [nodes, treeCells]; omega

private theorem width_le_cells (t : Tree) : width t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [width, Nat.max_le, treeCells]; omega

theorem prep_charge (t : Tree) (n k c : Nat)
    (hn : treeCells t ≤ n) (hw : width t ≤ k*(n+1).log2) :
    (prepEvents t).length * (c*(n+1)^2) ≤ 8*c*(n+1)^(k+4) := by
  have hb : 2^width t ≤ (n+1)^k := by
    calc
      _ ≤ 2^(k*(n+1).log2) := Nat.pow_le_pow_right (by decide) hw
      _ = (2^(n+1).log2)^k := by rw [Nat.mul_comm k, Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have ht := Nat.le_trans (nodes_le_cells t) hn
  have hwidth := Nat.le_trans (width_le_cells t) hn
  calc
    _ ≤ (nodes t*(8*(width t*2^width t)))*(c*(n+1)^2) :=
      Nat.mul_le_mul_right _ (prepEvents_le t (width t) (Nat.le_refl _))
    _ ≤ ((n+1)*(8*((n+1)*(n+1)^k)))*(c*(n+1)^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hb)))
    _ = _ := by
      rw [show k+4 = k+2+1+1 by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      ac_rfl

#print axioms prepEvents_le
#print axioms prep_charge


/-- Bounds the emitted RAM operations in the selected stages. The cost of
    constructing continuation objects, lowering checker instructions, computing
    key addresses, and the canonical comparison are not implicit here. -/
def tracedFrontendWork (bits : Bits) (k c : Nat) : Nat :=
  let n := bits.length
  emittedWork bits k c + (readPacket bits.toArray 0).trace.length*(c*(n+1)) +
  match interpretedDecode bits with
  | none => 0
  | some p =>
    (emitCode (checkerCode p.cnf p.cert (limitedCap bits p k))).2.length*(c*(n+1)) +
    if executeChecker p.cnf p.cert (limitedCap bits p k) then
      (prepEvents p.cert).length*(c*(n+1)^2)
    else 0

theorem traced_frontend_bound (bits : Bits) (k c : Nat) :
    tracedFrontendWork bits k c ≤ 345*c*(bits.length+1)^(k+4) := by
  let n := bits.length
  let D := (n+1)^(k+4)
  have base := emitted_work_bound bits k c
  have p2 : (n+1)^2 ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
  have p4 : (n+1)^4 ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
  have parse : (readPacket bits.toArray 0).trace.length*(c*(n+1)) ≤ c*D := by
    have h : (readPacket bits.toArray 0).trace.length ≤ bits.length+1 := by
      simpa using readPacket_bound bits.toArray 0 (Nat.zero_le _)
    calc
      _ ≤ (n+1)*(c*(n+1)) := Nat.mul_le_mul_right _ h
      _ = c*(n+1)^2 := by rw [Nat.pow_two]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ p2
  have add : 254*c*D+c*D+(82*c*D+8*c*D) = 345*c*D := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    have hm : 254*c+c+(82*c+8*c) = 345*c := by omega
    simpa only [Nat.add_mul] using congrArg (fun amount : Nat => amount*D) hm
  unfold tracedFrontendWork
  rw [interpretedDecode_eq]
  cases hd : decode bits with
  | none =>
    have larger : 254*c*D+c*D ≤ 345*c*D :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq add)
    simpa using Nat.le_trans (Nat.add_le_add base parse) larger
  | some p =>
    have enc := congrArg List.length (decode_canonical bits p hd)
    simp only [encode, List.length_append] at enc
    have hf : cnfCells p.cnf ≤ n := by have h := cnfBits_ge p.cnf; omega
    have ht : treeCells p.cert ≤ n := by have h := treeBits_ge p.cert; omega
    have size : (checkerCode p.cnf p.cert (limitedCap bits p k)).length =
        (checkerCode p.cnf p.cert (width p.cert)).length := by simp [checkerCode]
    have emit : (emitCode (checkerCode p.cnf p.cert (limitedCap bits p k))).2.length*(c*(n+1)) ≤
        82*c*D := by
      rw [emitCode_events, size]
      calc
        _ ≤ (82*(n+1)^3)*(c*(n+1)) :=
          Nat.mul_le_mul_right _ (full_checker_program_bound _ _ n hf ht)
        _ = 82*c*(n+1)^4 := by
          rw [show 4 = 3+1 by decide, Nat.pow_add, Nat.pow_one]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ p4
    have prep :
        (if executeChecker p.cnf p.cert (limitedCap bits p k) then
            (prepEvents p.cert).length*(c*(n+1)^2) else 0) ≤ 8*c*D := by
      split
      next ok =>
        rw [executeChecker_eq] at ok
        have w := ((checkDecomposition_spec _ _ _).mp ok).2.2
        exact prep_charge _ n k c ht (Nat.le_trans w (Nat.min_le_right _ _))
      next _ => exact Nat.zero_le _
    change _ + _ + (_ + _) ≤ _
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add base parse) (Nat.add_le_add emit prep))
      (Nat.le_of_eq add)

#print axioms traced_frontend_bound

end SatLogWidth.InterpretedFrontend
