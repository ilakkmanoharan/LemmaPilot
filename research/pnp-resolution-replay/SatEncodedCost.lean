import SatCheckerCost
import SatIndexedJoin

namespace SatLogWidth.Encoded

abbrev Bits := List Bool
abbrev Parser (α : Type) := Bits → Option (α × Bits)

/-- Little-endian binary payload. A true tag introduces one digit,
    and a false tag ends the numeral. -/
def putNat (n : Nat) : Bits :=
  if h : n = 0 then [false] else true :: (n % 2 == 1) :: putNat (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def getNat : Parser Nat
  | false :: rest => some (0, rest)
  | true :: bit :: rest => do
    let (n, tail) ← getNat rest
    pure ((if bit then 1 else 0) + 2*n, tail)
  | _ => none

theorem getNat_put (n : Nat) (rest : Bits) :
    getNat (putNat n ++ rest) = some (n, rest) := by
  rw [putNat]
  split
  · subst n
    rfl
  · rename_i h
    have smaller : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
    simp only [List.cons_append, getNat]
    rw [getNat_put (n / 2) rest]
    have hn : (if n % 2 == 1 then 1 else 0) + 2 * (n / 2) = n := by
      have hadd := Nat.mod_add_div n 2
      by_cases hm : n % 2 = 1
      · simp [hm] at hadd ⊢
        exact hadd
      · have hz : n % 2 = 0 := by omega
        simpa [hz] using hadd
    simpa using hn
termination_by n
decreasing_by exact smaller

def putList (put : α → Bits) : List α → Bits
  | [] => [false]
  | x :: xs => true :: (put x ++ putList put xs)

def getList (get : Parser α) : Nat → Parser (List α)
  | _, false :: rest => some ([], rest)
  | fuel+1, true :: rest => do
    let (x, tail) ← get rest
    let (xs, last) ← getList get fuel tail
    pure (x :: xs, last)
  | _, _ => none

theorem getList_put (put : α → Bits) (get : Parser α)
    (xs : List α) (inv : ∀ x ∈ xs, ∀ rest, get (put x ++ rest) = some (x, rest))
    (fuel : Nat) (hf : xs.length ≤ fuel) (rest : Bits) :
    getList get fuel (putList put xs ++ rest) = some (xs, rest) := by
  induction xs generalizing fuel rest with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have h : xs.length ≤ fuel := by simpa using hf
      have head := inv x (by simp) (putList put xs ++ rest)
      simp only [putList, List.cons_append, List.append_assoc, getList, head]
      change (do
        let (ys, last) ← getList get fuel (putList put xs ++ rest)
        pure (x :: ys, last)) = _
      rw [ih (fun y hy => inv y (by simp [hy])) fuel h rest]
      rfl

def putLit (l : Nat × Bool) : Bits := l.2 :: putNat l.1

def getLit : Parser (Nat × Bool)
  | [] => none
  | sign :: rest => do
    let (v, tail) ← getNat rest
    pure ((v, sign), tail)

theorem getLit_put (l : Nat × Bool) (rest : Bits) :
    getLit (putLit l ++ rest) = some (l, rest) := by
  cases l
  simp [putLit, getLit, getNat_put]

def putCNF : CNF → Bits := putList (putList putLit)

def getCNF (fuel : Nat) : Parser CNF := getList (getList getLit fuel) fuel

private theorem getCNF_put (f : CNF) (fuel : Nat) (h : cnfCells f ≤ fuel) (rest : Bits) :
    getCNF fuel (putCNF f ++ rest) = some (f, rest) := by
  apply getList_put
  · intro c hc tail
    exact getList_put putLit getLit c (fun l _ => getLit_put l) fuel
      (Nat.le_trans (literalCount_le_cells f c hc) h) tail
  · exact Nat.le_trans (clauseCount_le_cells f) h

def putTree : Tree → Bits
  | .empty => [false]
  | .node b f l r => true ::
      (putList putNat b ++ putCNF f ++ putTree l ++ putTree r)

def getTree (budget : Nat) : Nat → Parser Tree
  | _, false :: rest => some (.empty, rest)
  | fuel+1, true :: rest => do
    let (b, afterBag) ← getList getNat budget rest
    let (f, afterCNF) ← getCNF budget afterBag
    let (l, afterLeft) ← getTree budget fuel afterCNF
    let (r, afterRight) ← getTree budget fuel afterLeft
    pure (.node b f l r, afterRight)
  | _, _ => none

theorem getTree_put (t : Tree) (budget fuel : Nat)
    (hb : treeCells t ≤ budget) (hf : treeCells t ≤ fuel) (rest : Bits) :
    getTree budget fuel (putTree t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | empty => cases fuel <;> rfl
  | node b f l r il ir =>
    cases fuel with
    | zero => simp [treeCells] at hf
    | succ fuel =>
      have bagBound : b.length ≤ budget := by simp only [treeCells] at hb; omega
      have cnfBound : cnfCells f ≤ budget := by simp only [treeCells] at hb; omega
      have hl : treeCells l ≤ budget := by simp only [treeCells] at hb; omega
      have hr : treeCells r ≤ budget := by simp only [treeCells] at hb; omega
      have fl : treeCells l ≤ fuel := by simp only [treeCells] at hf; omega
      have fr : treeCells r ≤ fuel := by simp only [treeCells] at hf; omega
      simp only [putTree, List.cons_append, List.append_assoc, getTree]
      rw [getList_put putNat getNat b (fun v _ => getNat_put v) budget bagBound]
      simp only [Bind.bind, Option.bind]
      simp only [getCNF_put f budget cnfBound, il fuel hl fl, ir fuel hr fr]
      rfl


private theorem putList_length_ge (put : α → Bits) (weight : α → Nat)
    (h : ∀ x, weight x ≤ (put x).length) (xs : List α) :
    (xs.map (fun x => 1 + weight x)).sum ≤ (putList put xs).length := by
  induction xs with
  | nil => simp [putList]
  | cons x xs ih =>
    have hx := h x
    simp only [putList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

private theorem putList_count_le (put : α → Bits) (xs : List α) :
    xs.length ≤ (putList put xs).length := by
  induction xs with
  | nil => simp [putList]
  | cons x xs ih => simp only [putList, List.length_cons, List.length_append]; omega

private theorem cnfCells_eq (f : CNF) :
    cnfCells f = (f.map (fun c => 1 + c.length)).sum := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [cnfCells, ih]

theorem cnfBits_ge (f : CNF) : cnfCells f ≤ (putCNF f).length := by
  rw [cnfCells_eq]
  apply putList_length_ge
  intro xs
  exact putList_count_le putLit xs

theorem treeBits_ge (t : Tree) : treeCells t ≤ (putTree t).length := by
  induction t with
  | empty => decide
  | node b f l r il ir =>
    have hbag : b.length ≤ (putList putNat b).length := by
      exact putList_count_le putNat b
    have hcnf := cnfBits_ge f
    simp only [treeCells, putTree, List.length_cons, List.length_append]
    omega

private theorem nodes_le_cells (t : Tree) : nodes t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir =>
    simp only [nodes, treeCells]
    omega

structure Packet where
  cap : Nat
  cnf : CNF
  cert : Tree

def encode (p : Packet) : Bits := putNat p.cap ++ putCNF p.cnf ++ putTree p.cert

def decode (bits : Bits) : Option Packet := do
  let (cap, afterCap) ← getNat bits
  let (f, afterCNF) ← getCNF bits.length afterCap
  let (t, tail) ← getTree bits.length bits.length afterCNF
  let p : Packet := ⟨cap, f, t⟩
  if tail.isEmpty && (encode p == bits) then some p else none

theorem decode_encode (p : Packet) : decode (encode p) = some p := by
  have hf : cnfCells p.cnf ≤ (encode p).length := by
    have := cnfBits_ge p.cnf
    simp only [encode, List.length_append]
    omega
  have ht : treeCells p.cert ≤ (encode p).length := by
    have := treeBits_ge p.cert
    simp only [encode, List.length_append]
    omega
  unfold decode
  have hcap : getNat (encode p) = some (p.cap, putCNF p.cnf ++ putTree p.cert) := by
    simpa only [encode, List.append_assoc] using
      getNat_put p.cap (putCNF p.cnf ++ putTree p.cert)
  rw [hcap]
  simp only [Bind.bind, Option.bind]
  rw [getCNF_put _ _ hf]
  have htree := getTree_put p.cert (encode p).length (encode p).length ht ht []
  simp only [List.append_nil] at htree
  simp only [htree]
  cases p
  simp [encode]

theorem decode_canonical (bits : Bits) (p : Packet) :
    decode bits = some p → encode p = bits := by
  cases ha : getNat bits with
  | none => simp [decode, ha, Bind.bind, Option.bind]
  | some value =>
    obtain ⟨cap, afterCap⟩ := value
    cases hb : getCNF bits.length afterCap with
    | none => simp [decode, ha, hb, Bind.bind, Option.bind]
    | some value =>
      obtain ⟨f, afterCNF⟩ := value
      cases hc : getTree bits.length bits.length afterCNF with
      | none => simp [decode, ha, hb, hc, Bind.bind, Option.bind]
      | some value =>
        obtain ⟨t, tail⟩ := value
        simp only [decode, ha, hb, hc, Bind.bind, Option.bind]
        split
        · rename_i h
          intro eq
          cases Option.some.inj eq
          exact (show tail.isEmpty = true ∧ encode ⟨cap, f, t⟩ = bits from
            by simpa only [Bool.and_eq_true, beq_iff_eq] using h).2
        · simp

def limitedCap (bits : Bits) (p : Packet) (k : Nat) : Nat :=
  min p.cap (k * (bits.length+1).log2)

def run (bits : Bits) (k : Nat) : Option Bool := do
  let p ← decode bits
  checkedIndexedSAT p.cnf p.cert (limitedCap bits p k)

theorem run_encode (p : Packet) (k : Nat) :
    run (encode p) k = checkedSAT p.cnf p.cert (limitedCap (encode p) p k) := by
  unfold run
  rw [decode_encode]
  exact checkedIndexedSAT_eq _ _ _

theorem run_sound (bits : Bits) (p : Packet) (k : Nat) (answer : Bool)
    (hd : decode bits = some p) (hr : run bits k = some answer) :
    answer = true ↔ ∃ m, holds p.cnf m := by
  unfold run at hr
  rw [hd] at hr
  change checkedIndexedSAT p.cnf p.cert (limitedCap bits p k) = some answer at hr
  rw [checkedIndexedSAT_eq] at hr
  exact (checkedSAT_spec _ _ _ _ hr).2.2

/-- Uniform bit-cost ledger after decoding. A rejected certificate is
    charged for validation but does not execute any trie joins.
    The codec reserve allows repeated linear copies and linear arithmetic
    costs over the explicit bit input. This is a bit-cost abstraction of
    the Lean executable stages, not an instruction count for compiled code. -/
def packetBitWork (bits : Bits) (k c : Nat) : Nat :=
  let n := bits.length
  c*(n+1)^3 + match decode bits with
  | none => 0
  | some p =>
    checkerBitWork p.cnf p.cert n c +
      if checkDecomposition p.cnf p.cert (limitedCap bits p k) then
        chargedIndexedWork p.cert n c
      else 0

theorem packet_bit_bound (bits : Bits) (k c : Nat) :
    packetBitWork bits k c ≤ 55*c*(bits.length+1)^(k+4) := by
  let n := bits.length
  let target := (n+1)^(k+4)
  have p3 : (n+1)^3 ≤ target := Nat.pow_le_pow_right (by omega) (by omega)
  have p4 : (n+1)^4 ≤ target := Nat.pow_le_pow_right (by omega) (by omega)
  have decodeBound := Nat.mul_le_mul_left c p3
  have small : c*target ≤ 55*c*target := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (c*target) (show 1 ≤ 55 by decide)
  unfold packetBitWork
  change c*(n+1)^3 + _ ≤ 55*c*target
  cases hd : decode bits with
  | none =>
    simp only [Nat.add_zero]
    exact Nat.le_trans decodeBound small
  | some p =>
    have enc := decode_canonical bits p hd
    have hf : cnfCells p.cnf ≤ n := by
      have h := cnfBits_ge p.cnf
      have he := congrArg List.length enc
      simp only [encode, List.length_append] at he
      omega
    have ht : treeCells p.cert ≤ n := by
      have h := treeBits_ge p.cert
      have he := congrArg List.length enc
      simp only [encode, List.length_append] at he
      omega
    have ch := Nat.le_trans (checker_bit_bound p.cnf p.cert n c hf ht)
      (Nat.mul_le_mul_left (48*c) p4)
    have tr :
        (if checkDecomposition p.cnf p.cert (limitedCap bits p k) then
            chargedIndexedWork p.cert n c else 0) ≤ 6*c*target := by
      split
      next ok =>
        have w := ((checkDecomposition_spec _ _ _).mp ok).2.2
        have limit : width p.cert ≤ k * (n+1).log2 :=
          Nat.le_trans w (Nat.min_le_right _ _)
        exact indexed_log_width_work _ n k c
          (by have h := nodes_le_cells p.cert; omega) limit
      next _ => exact Nat.zero_le _
    have bound := Nat.add_le_add decodeBound (Nat.add_le_add ch tr)
    have combine : c*target + (48*c*target + 6*c*target) = 55*c*target := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact congrArg (fun x : Nat => x * target) (by omega)
    exact Nat.le_trans bound (Nat.le_of_eq combine)

example : (decode [false, false, false, true]).isNone = true := by decide
example : (decode [true, true]).isNone = true := by decide

#print axioms decode_encode
#print axioms decode_canonical
#print axioms run_sound
#print axioms packet_bit_bound

end SatLogWidth.Encoded
