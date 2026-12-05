import SatEncodedCost

namespace SatLogWidth.BitMachine

open Encoded

/-- Finite read/write instructions. Each transition reads at most one input
    bit or pushes one output bit on the output tape. EOF is separately tested. -/
inductive Instruction (pc : Type) where
  | read (zero one eof : pc)
  | write (bit : Bool) (next : pc)
  | stop (accept : Bool)

structure Halted where
  accept : Bool
  unread : Bits
  outputRev : Bits
  deriving DecidableEq, Repr

def execute (code : pc → Instruction pc) :
    Nat → pc → Bits → Bits → Option Halted
  | 0, _, _, _ => none
  | fuel+1, atPC, input, outputRev =>
    match code atPC with
    | .stop ok => some ⟨ok, input, outputRev⟩
    | .write bit next => execute code fuel next input (bit :: outputRev)
    | .read zero one eof =>
      match input with
      | [] => execute code fuel eof [] outputRev
      | false :: rest => execute code fuel zero rest outputRev
      | true :: rest => execute code fuel one rest outputRev

inductive NatPC where
  | tag | digit | emitZero | emitOne | accept | reject

def natCode : NatPC → Instruction NatPC
  | .tag => .read .accept .digit .reject
  | .digit => .read .emitZero .emitOne .reject
  | .emitZero => .write false .tag
  | .emitOne => .write true .tag
  | .accept => .stop true
  | .reject => .stop false

/-- Interpret an output tape whose most significant bit is at its head. -/
def fromRev (digits : Bits) : Nat :=
  digits.foldl (fun n bit => (if bit then 1 else 0) + 2*n) 0

def natResult (answer : Option Halted) : Option (Nat × Bits) := do
  let h ← answer
  if h.accept then some (fromRev h.outputRev, h.unread) else none

private theorem fromRev_append (a b : Bits) :
    fromRev (a ++ b) = b.foldl (fun n bit => (if bit then 1 else 0) + 2*n) (fromRev a) := by
  simp [fromRev, List.foldl_append]

def parseDigits : Parser Bits
  | false :: rest => some ([], rest)
  | true :: bit :: rest => do
    let (digits, tail) ← parseDigits rest
    pure (digits ++ [bit], tail)
  | _ => none

theorem parseDigits_value (input : Bits) :
    (parseDigits input).map (fun (digits, tail) => (fromRev digits, tail)) =
      getNat input := by
  match input with
  | [] | [true] => rfl
  | false :: rest => rfl
  | true :: bit :: rest =>
    have ih := parseDigits_value rest
    cases h : parseDigits rest with
    | none =>
      simp only [h, Option.map_none] at ih
      simp [parseDigits, getNat, h, ← ih]
    | some pair =>
      obtain ⟨digits, tail⟩ := pair
      simp only [h, Option.map_some] at ih
      simp [parseDigits, getNat, h, ← ih, fromRev_append]
termination_by input.length

private def tapeResult (answer : Option Halted) : Option (Bits × Bits) := do
  let r ← answer
  if r.accept then some (r.outputRev, r.unread) else none

/-- At most two transitions per input bit, plus two, suffice even at EOF. -/
theorem numeral_tape_sim (input acc : Bits) (fuel : Nat)
    (h : 2*input.length+2 ≤ fuel) :
    tapeResult (execute natCode fuel .tag input acc) =
      (parseDigits input).map (fun (ds, tail) => (ds ++ acc, tail)) := by
  match input with
  | [] =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+2 := ⟨fuel-2, by simp at h; omega⟩
    rfl
  | false :: rest =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+2 := ⟨fuel-2, by simp at h; omega⟩
    rfl
  | [true] =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+3 := ⟨fuel-3, by simp at h; omega⟩
    rfl
  | true :: b :: rest =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+3 := ⟨fuel-3, by simp at h; omega⟩
    have hm : 2*rest.length+2 ≤ m := by simp at h; omega
    have ih := numeral_tape_sim rest (b :: acc) m hm
    have step : execute natCode (m+3) .tag (true :: b :: rest) acc =
        execute natCode m .tag rest (b :: acc) := by cases b <;> rfl
    rw [step, ih]
    cases he : parseDigits rest <;> simp [parseDigits, he, List.append_assoc]
termination_by input.length

theorem numeral_sim (input : Bits) (fuel : Nat) (h : 2*input.length+2 ≤ fuel) :
    natResult (execute natCode fuel .tag input []) = getNat input := by
  have relation (r : Option Halted) : natResult r =
      (tapeResult r).map (fun (digits, tail) => (fromRev digits, tail)) := by
    cases r with
    | none => rfl
    | some v => cases v.accept <;> simp [natResult, tapeResult, *]
  rw [relation, numeral_tape_sim input [] fuel h]
  simpa only [List.append_nil, Option.map_map, Function.comp_def] using parseDigits_value input

inductive MatchPC where
  | compare (expected : Bits)
  | yes | no

def matchCode : MatchPC → Instruction MatchPC
  | .compare [] => .read .no .no .yes
  | .compare (false :: rest) => .read (.compare rest) .no .no
  | .compare (true :: rest) => .read .no (.compare rest) .no
  | .yes => .stop true
  | .no => .stop false

def decision (r : Option Halted) : Option Bool := r.map Halted.accept

/-- Exact bit comparison, usable for token equality in the checker. -/
theorem match_sim (expected input : Bits) (fuel : Nat) (h : expected.length+2 ≤ fuel) :
    decision (execute matchCode fuel (.compare expected) input []) = some (expected == input) := by
  induction expected generalizing input fuel with
  | nil =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+2 := ⟨fuel-2, by simp at h; omega⟩
    cases input with
    | nil => rfl
    | cons bit rest => cases bit <;> rfl
  | cons bit rest ih =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+1 := ⟨fuel-1, by simp at h; omega⟩
    have hm : rest.length+2 ≤ m := by simp at h; omega
    cases m with
    | zero => omega
    | succ m =>
      cases input with
      | nil => cases bit <;> rfl
      | cons b tail =>
        cases bit <;> cases b
        · exact ih tail (m+1) hm
        · rfl
        · rfl
        · exact ih tail (m+1) hm

inductive TriePC where
  | at (trie : BitTrie)
  | answer (value : Bool)

def trieCode : TriePC → Instruction TriePC
  | .at .empty => .stop false
  | .at (.node terminal zero one) => .read (.at zero) (.at one) (.answer terminal)
  | .answer value => .stop value

/-- The machine executes a lookup over a supplied read-only trie. -/
theorem trie_lookup_sim (trie : BitTrie) (key : Bits) (fuel : Nat)
    (h : key.length+2 ≤ fuel) :
    decision (execute trieCode fuel (.at trie) key []) = some (trie.contains key) := by
  induction key generalizing trie fuel with
  | nil =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+2 := ⟨fuel-2, by simp at h; omega⟩
    cases trie <;> rfl
  | cons bit rest ih =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m+1 := ⟨fuel-1, by simp at h; omega⟩
    have hm : rest.length+2 ≤ m := by simp at h; omega
    cases trie with
    | empty => rfl
    | node terminal zero one =>
      cases bit
      · exact ih zero m hm
      · exact ih one m hm

#print axioms numeral_sim
#print axioms match_sim
#print axioms trie_lookup_sim


/-- Host orchestration with a finite-control machine for numeral scanning. -/
def machineNat (bits : Bits) : Option (Nat × Bits) :=
  natResult (execute natCode (2*bits.length+2) .tag bits [])

theorem machineNat_eq : machineNat = getNat := by
  funext bits
  exact numeral_sim bits _ (Nat.le_refl _)

private def readLiteral (readNat : Parser Nat) : Parser (Nat × Bool)
  | [] => none
  | sign :: rest => do
    let (v, tail) ← readNat rest
    pure ((v, sign), tail)

private def readCNF (readNat : Parser Nat) (budget : Nat) : Parser CNF :=
  getList (getList (readLiteral readNat) budget) budget

private def readTree (readNat : Parser Nat) (budget : Nat) : Nat → Parser Tree
  | _, false :: rest => some (.empty, rest)
  | fuel+1, true :: rest => do
    let (bag, afterBag) ← getList readNat budget rest
    let (localCNF, afterCNF) ← readCNF readNat budget afterBag
    let (l, afterLeft) ← readTree readNat budget fuel afterCNF
    let (r, tail) ← readTree readNat budget fuel afterLeft
    pure (.node bag localCNF l r, tail)
  | _, _ => none

private theorem readTree_eq (budget fuel : Nat) (bits : Bits) :
    readTree getNat budget fuel bits = getTree budget fuel bits := by
  induction fuel generalizing bits with
  | zero => cases bits with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  | succ fuel ih =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      cases b
      · rfl
      · simp only [readTree, getTree, ih]
        rfl

def eqBits (expected input : Bits) : Bool :=
  (decision (execute matchCode (expected.length+2) (.compare expected) input [])).getD false

theorem eqBits_eq (expected input : Bits) : eqBits expected input = (expected == input) := by
  unfold eqBits
  rw [match_sim _ _ _ (Nat.le_refl _)]
  rfl

def machineDecode (bits : Bits) : Option Packet := do
  let (cap, afterCap) ← machineNat bits
  let (f, afterCNF) ← readCNF machineNat bits.length afterCap
  let (t, tail) ← readTree machineNat bits.length bits.length afterCNF
  let p : Packet := ⟨cap, f, t⟩
  if tail.isEmpty && eqBits (encode p) bits then some p else none

theorem machineDecode_eq (bits : Bits) : machineDecode bits = decode bits := by
  simp only [machineDecode, machineNat_eq, readTree_eq, eqBits_eq, decode]
  rfl

private theorem putNat_injective {a b : Nat} (h : putNat a = putNat b) : a = b := by
  have x := getNat_put a []
  have y := getNat_put b []
  rw [h, y] at x
  exact congrArg Prod.fst (Option.some.inj x).symm

def member (xs : List Nat) (n : Nat) : Bool :=
  xs.any (fun v => eqBits (putNat v) (putNat n))

theorem member_eq (xs : List Nat) (n : Nat) : member xs n = xs.contains n := by
  have h (v : Nat) : eqBits (putNat v) (putNat n) = (v == n) := by
    rw [eqBits_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨putNat_injective, congrArg putNat⟩
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change ((eqBits (putNat v) (putNat n)) || member vs n) = _
    rw [h, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def checkTreeUsing (contains : List Nat → Nat → Bool) : Tree → Bool
  | .empty => true
  | .node b f l r =>
    let overlap := fun xs ys allowed => xs.all (fun v => !contains ys v || contains allowed v)
    f.all (fun c => c.all (fun lit => contains b lit.1)) &&
      checkTreeUsing contains l && checkTreeUsing contains r &&
      overlap (support l) b (bag l) && overlap (support r) b (bag r) &&
      overlap (support l) (support r) b

private theorem checkTreeUsing_eq (t : Tree) : checkTreeUsing member t = checkTree t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    simp only [checkTreeUsing, checkTree, checkCovered, checkOverlap, member_eq, il, ir]

private theorem clauseBits_injective {a b : List (Nat × Bool)}
    (h : putList putLit a = putList putLit b) : a = b := by
  let fuel := max a.length b.length
  have ha := getList_put putLit getLit a (fun l _ => getLit_put l) fuel
    (Nat.le_max_left _ _) []
  have hb := getList_put putLit getLit b (fun l _ => getLit_put l) fuel
    (Nat.le_max_right _ _) []
  rw [h, hb] at ha
  exact congrArg Prod.fst (Option.some.inj ha).symm

@[instance_reducible] private def clauseBEq : BEq (List (Nat × Bool)) :=
  ⟨fun a b => eqBits (putList putLit a) (putList putLit b)⟩

private theorem clauseBEq_eq : clauseBEq = (inferInstance : BEq (List (Nat × Bool))) := by
  have h : @BEq.beq _ clauseBEq = @BEq.beq (List (Nat × Bool)) inferInstance := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    change eqBits (putList putLit a) (putList putLit b) = true ↔ (a == b) = true
    rw [eqBits_eq]
    simp only [beq_iff_eq]
    exact ⟨clauseBits_injective, congrArg (putList putLit)⟩
  exact congrArg BEq.mk h

def machineCheck (f : CNF) (t : Tree) (cap : Nat) : Bool :=
  checkTreeUsing member t && (@List.isPerm _ clauseBEq (formula t) f) && decide (width t ≤ cap)

theorem machineCheck_eq (f : CNF) (t : Tree) (cap : Nat) :
    machineCheck f t cap = checkDecomposition f t cap := by
  unfold machineCheck checkDecomposition
  rw [checkTreeUsing_eq, clauseBEq_eq]

def machineLookup (trie : BitTrie) (key : Bits) : Bool :=
  (decision (execute trieCode (key.length+2) (.at trie) key [])).getD false

theorem machineLookup_eq (trie : BitTrie) (key : Bits) :
    machineLookup trie key = trie.contains key := by
  unfold machineLookup
  rw [trie_lookup_sim _ _ _ (Nat.le_refl _)]
  rfl

def machineTable : Tree → List Assignment
  | .empty => rows []
  | .node b f l r =>
    let sharedL := (bag l).filter (fun v => b.contains v)
    let sharedR := (bag r).filter (fun v => b.contains v)
    let left := BitTrie.build ((machineTable l).map (fun a => sharedL.map a))
    let right := BitTrie.build ((machineTable r).map (fun a => sharedR.map a))
    (rows b).filter fun a =>
      readback f a && machineLookup left (sharedL.map a) && machineLookup right (sharedR.map a)

theorem machineTable_eq (t : Tree) : machineTable t = indexedTable t := by
  induction t with
  | empty => rfl
  | node b f l r il ir => simp only [machineTable, indexedTable, machineLookup_eq, il, ir]

def stagedRun (bits : Bits) (k : Nat) : Option Bool := do
  let p ← machineDecode bits
  if machineCheck p.cnf p.cert (limitedCap bits p k) then
    some (!(machineTable p.cert).isEmpty)
  else none

theorem stagedRun_eq (bits : Bits) (k : Nat) : stagedRun bits k = Encoded.run bits k := by
  simp only [stagedRun, Encoded.run, machineDecode_eq, machineCheck_eq,
    machineTable_eq, checkedIndexedSAT]

#print axioms stagedRun_eq


/-- Input-independent transition reserves for a straight-line sequence of
    dispatched bit-machine calls. Traces of the remaining host control are
    deliberately not implicit in these budgets. -/
inductive CallBudget where
  | numeral (inputBits : Nat)
  | compare (expectedBits : Nat)
  | lookup (keyBits : Nat)

def CallBudget.width : CallBudget → Nat
  | .numeral n | .compare n | .lookup n => n

def CallBudget.fuel : CallBudget → Nat
  | .numeral n => 2*n+2
  | .compare n | .lookup n => n+2

def dispatchFuel (calls : List CallBudget) : Nat := (calls.map CallBudget.fuel).sum

theorem dispatchFuel_le (calls : List CallBudget) (n : Nat)
    (h : ∀ call ∈ calls, call.width ≤ n) :
    dispatchFuel calls ≤ calls.length * (2*n+2) := by
  induction calls with
  | nil => simp [dispatchFuel]
  | cons call rest ih =>
    have first : call.fuel ≤ 2*n+2 := by
      have bound := h call (by simp)
      cases call <;> simp only [CallBudget.fuel, CallBudget.width] at * <;> omega
    have tail := ih (fun other ho => h other (by simp [ho]))
    simp only [dispatchFuel, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul] at tail ⊢
    omega

#print axioms dispatchFuel_le

end SatLogWidth.BitMachine
