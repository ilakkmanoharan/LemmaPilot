import SatFlatArena

namespace SatLogWidth.UnifiedRAM

inductive Event
  | control
  | reset
  | allocate (address : Nat)
  | read (address : Nat)
  | indexAlloc (address : Nat)
  | indexRead (address : Nat)
  | indexWrite (address : Nat)
  deriving DecidableEq, Repr

inductive Instr
  | resetData
  | allocate (value : Nat)
  | readEq (a b : Nat)
  | readLe (a b : Nat)
  | push (value : Bool)
  | bor | band | bnot
  | clearTally
  | tally (a b : Nat) (delta : Int)
  | tallyZero
  | indexAlloc
  | emit (instruction : Instr)
  | bufferBit (value : Bool)
  | copyIndex (address : Nat)
  | inputRead (address : Nat)
  | indexRead (address : Nat)
  | indexWrite (address : Nat) (value : Bool)

structure State where
  data : Array Nat
  index : Array Bool
  stack : List Bool
  balance : Int
  code : Array Instr

def initial : State := ⟨#[], #[], [], 0, #[]⟩

/-- One interpreter returns its updated state and the events actually issued.
    Index operations address a supplied finite heap. Reset discards the
    current data-region handle; this model has no reclamation operation. -/
def step (s : State) : Instr → State × List Event
  | .resetData => ({s with data := #[]}, [.reset])
  | .allocate value =>
    ({s with data := s.data.push value}, [.allocate s.data.size])
  | .readEq a b =>
    ({s with stack := (s.data[a]? == s.data[b]?) :: s.stack}, [.read a, .read b, .control])
  | .readLe a b =>
    ({s with stack := decide (s.data[a]?.getD 0 ≤ s.data[b]?.getD 0) :: s.stack},
      [.read a, .read b, .control])
  | .push value => ({s with stack := value :: s.stack}, [.control])
  | .bor =>
    ({s with stack := (s.stack.headD false || s.stack.tail.headD false) :: s.stack.tail.tail},
      [.control])
  | .band =>
    ({s with stack := (s.stack.headD false && s.stack.tail.headD false) :: s.stack.tail.tail},
      [.control])
  | .bnot =>
    ({s with stack := (!s.stack.headD false) :: s.stack.tail}, [.control])
  | .clearTally => ({s with balance := 0}, [.control])
  | .tally a b delta =>
    ({s with balance := s.balance + if s.data[a]? == s.data[b]? then delta else 0},
      [.read a, .read b, .control])
  | .tallyZero => ({s with stack := (s.balance == 0) :: s.stack}, [.control])
  | .indexAlloc => ({s with index := s.index.push false}, [.indexAlloc s.index.size])
  | .emit instruction =>
    ({s with code := s.code.push instruction}, [.allocate s.code.size])
  | .bufferBit bit =>
    ({s with data := s.data.push (if bit then 1 else 0)}, [.allocate s.data.size])
  | .copyIndex address =>
    ({s with data := s.data.push (if s.index[address]?.getD false then 1 else 0)},
      [.indexRead address, .allocate s.data.size])
  | .inputRead address =>
    let value := s.index[address]?
    ({s with stack := value.getD false :: value.isSome :: s.stack}, [.indexRead address])
  | .indexRead address =>
    ({s with stack := s.index[address]?.getD false :: s.stack}, [.indexRead address])
  | .indexWrite address value =>
    ({s with index := s.index.setIfInBounds address value}, [.indexWrite address])

def execute : List Instr → State → State × List Event
  | [], s => (s, [])
  | op :: ops, s =>
    let (updated, events) := step s op
    let (result, rest) := execute ops updated
    (result, events ++ rest)

theorem execute_append (a b : List Instr) (s : State) :
    execute (a ++ b) s =
      let first := execute a s
      let second := execute b first.1
      (second.1, first.2 ++ second.2) := by
  induction a generalizing s with
  | nil => simp [execute]
  | cons op ops ih => simp only [List.cons_append, execute, ih, List.append_assoc]

theorem execute_events (program : List Instr) (s : State) :
    (execute program s).2.length ≤ 3*program.length := by
  induction program generalizing s with
  | nil => simp [execute]
  | cons op ops ih =>
    have head : (step s op).2.length ≤ 3 := by cases op <;> simp [step]
    have tail := ih (step s op).1
    simp only [execute, List.length_append, List.length_cons]
    omega

theorem index_read (s : State) (i : Nat) :
    (execute [.indexRead i] s).1.stack = s.index[i]?.getD false :: s.stack := rfl

theorem index_write (s : State) (i : Nat) (b : Bool) :
    (execute [.indexWrite i b] s).1.index = s.index.setIfInBounds i b := rfl

/-- Flat membership record: cell 0 contains the needle, followed by the
    searchable cells. Load it with explicit one-cell allocation commands. -/
def record (needle : Nat) (haystack : List Nat) : List Instr :=
  .resetData :: (needle :: haystack).map Instr.allocate

theorem allocate_record (xs : List Nat) (s : State) :
    (execute (xs.map Instr.allocate) s).1 =
      { s with data := s.data ++ xs.toArray } := by
  induction xs generalizing s with
  | nil => simp [execute]
  | cons x rest ih =>
    simp only [List.map_cons, execute, step, ih]
    rw [List.toArray_cons, Array.push_eq_append, Array.append_assoc]

theorem record_exec (x : Nat) (xs : List Nat) (s : State) :
    (execute (record x xs) s).1 = {s with data := (x :: xs).toArray} := by
  simp [record, execute, step, allocate_record]

/-- Compare the first word against all addresses in the record.
    Both branches of the Boolean OR are executed. -/
def probes (start : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => [.readEq 0 start, .bor] ++ probes (start+1) n

theorem probe_exec (s : State) (start count : Nat) (x : Nat) (xs : List Nat)
    (data : s.data = (x :: xs).toArray) (startPos : Nat) (head : start = startPos+1)
    (h : startPos + count ≤ xs.length) (carry : Bool) (tail : List Bool)
    (stack : s.stack = carry :: tail) :
    (execute (probes start count) s).1.stack =
      (((xs.drop startPos).take count).any (fun v => x == v) || carry) :: tail := by
  induction count generalizing s start startPos carry with
  | zero => simp [probes, execute, stack]
  | succ count ih =>
    subst start
    have hpos : startPos < xs.length := by omega
    cases hd : xs.drop startPos with
    | nil =>
      have he := List.drop_eq_nil_iff.mp hd
      omega
    | cons v rest =>
      have hpeek : xs[startPos]? = some v := by
        rw [← List.head?_drop, hd]
        rfl
      have ht : xs.drop (startPos+1) = rest := by rw [← List.tail_drop, hd]; rfl
      have readEq : ((s.data[0]? == s.data[startPos+1]?)) = (x == v) := by
        rw [data]
        simp [hpeek]
      let next : State := {s with stack := ((x == v) || carry) :: tail}
      have eqStep : (execute [.readEq 0 (startPos+1), .bor] s).1 = next := by
        simp [execute, step, next, readEq, stack]
      rw [probes, execute_append]
      change (execute (probes (startPos+1+1) count)
        (execute [.readEq 0 (startPos+1), .bor] s).1).1.stack = _
      rw [eqStep, ih (s := next) (start := startPos+1+1) (startPos := startPos+1)
        (carry := (x == v) || carry) (data := data) (head := rfl) (h := by omega) (stack := rfl)]
      simp [ht, Bool.or_assoc, Bool.or_comm]

def memberCode (x : Nat) (xs : List Nat) : List Instr :=
  record x xs ++ [.push false] ++ probes 1 xs.length

theorem member_exec (x : Nat) (xs : List Nat) (s : State) :
    (execute (memberCode x xs) s).1.stack = xs.contains x :: s.stack := by
  simp only [memberCode, List.append_assoc, execute_append, record_exec]
  change (execute (probes 1 xs.length)
    { s with data := (x :: xs).toArray, stack := false :: s.stack }).1.stack = _
  rw [probe_exec _ 1 _ x xs rfl 0 rfl (by simp) false s.stack rfl]
  simp only [List.drop_zero, List.take_length, Bool.or_false, List.cons.injEq, and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_iff_mem, beq_iff_eq]
  exact ⟨fun ⟨v, hv, he⟩ => he.symm ▸ hv, fun hx => ⟨x, hx, rfl⟩⟩


/-- The host builds these records from the certificate. The executed
    program consumes a flat instruction stream and reads only RAM cells. -/
inductive Expr
  | value (b : Bool)
  | member (needle : Nat) (cells : List Nat)
  | neg (a : Expr)
  | and (a b : Expr)
  | or (a b : Expr)

def Expr.eval : Expr → Bool
  | .value b => b
  | .member x xs => xs.contains x
  | .neg a => !a.eval
  | .and a b => a.eval && b.eval
  | .or a b => a.eval || b.eval

def Expr.compile : Expr → List Instr
  | .value b => [.push b]
  | .member x xs => memberCode x xs
  | .neg a => a.compile ++ [.bnot]
  | .and a b => a.compile ++ b.compile ++ [.band]
  | .or a b => a.compile ++ b.compile ++ [.bor]

theorem expr_exec (e : Expr) (s : State) :
    (execute e.compile s).1.stack = e.eval :: s.stack := by
  induction e generalizing s with
  | value b => rfl
  | member x xs => exact member_exec x xs s
  | neg a ih =>
    simp [Expr.compile, Expr.eval, execute_append, execute, step, ih]
  | and a b ia ib =>
    simp [Expr.compile, Expr.eval, execute_append, execute, step, ia, ib, Bool.and_comm]
  | or a b ia ib =>
    simp [Expr.compile, Expr.eval, execute_append, execute, step, ia, ib, Bool.or_comm]

def allExpr (f : α → Expr) : List α → Expr
  | [] => .value true
  | x :: xs => .and (f x) (allExpr f xs)

theorem allExpr_eval (f : α → Expr) (xs : List α) :
    (allExpr f xs).eval = xs.all (fun x => (f x).eval) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [allExpr, Expr.eval, ih]

def coverExpr (f : CNF) (b : List Nat) : Expr :=
  allExpr (fun c => allExpr (fun l => .member l.1 b) c) f

def overlapExpr (xs ys allowed : List Nat) : Expr :=
  allExpr (fun v => .or (.neg (.member v ys)) (.member v allowed)) xs

def treeExpr : Tree → Expr
  | .empty => .value true
  | .node b f l r =>
    .and (coverExpr f b) (.and (treeExpr l) (.and (treeExpr r)
      (.and (overlapExpr (support l) b (bag l))
        (.and (overlapExpr (support r) b (bag r))
          (overlapExpr (support l) (support r) b)))))

theorem treeExpr_eval (t : Tree) : (treeExpr t).eval = checkTree t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    simp only [treeExpr, Expr.eval, coverExpr, overlapExpr, allExpr_eval, il, ir,
      checkTree, checkCovered, checkOverlap]
    ac_rfl

def flatChecker (program : List Instr) : Bool × List Event :=
  let result := execute program initial
  (result.1.stack.headD false, result.2)

theorem flatChecker_correct (t : Tree) :
    (flatChecker (treeExpr t).compile).1 = checkTree t := by
  simp only [flatChecker, expr_exec, treeExpr_eval, List.headD_cons]

/-- The index uses the same interpreter as the checker. The supplied
    heap has already been zero-allocated by the finite-array solver. -/
def indexProgram (keys : List (List Bool)) (queries : List (List Bool)) : List Instr :=
  keys.map (fun k => .indexWrite (ConcreteRAM.rank k) true) ++
    queries.map (fun k => .indexRead (ConcreteRAM.rank k))

theorem indexFill_eq (keys : List (List Bool)) (s : State) :
    (execute (keys.map (fun k => Instr.indexWrite (ConcreteRAM.rank k) true)) s).1.index =
      ConcreteRAM.fill keys s.index := by
  induction keys generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, execute, step, ih]
    rfl

theorem indexQueries_eq (queries : List (List Bool)) (s : State) :
    (execute (queries.map (fun k => Instr.indexRead (ConcreteRAM.rank k))) s).1.stack =
      (queries.map (ConcreteRAM.load s.index)).reverse ++ s.stack := by
  induction queries generalizing s with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, execute, step, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append, ConcreteRAM.load]

theorem indexProgram_eq (keys queries : List (List Bool)) (s : State) :
    (execute (indexProgram keys queries) s).1.stack =
      (queries.map (ConcreteRAM.load (ConcreteRAM.fill keys s.index))).reverse ++ s.stack := by
  have hs (key : List (List Bool)) (s : State) :
      (execute (key.map (fun k => Instr.indexWrite (ConcreteRAM.rank k) true)) s).1.stack =
        s.stack := by
    induction key generalizing s with
    | nil => rfl
    | cons k ks ih => simp only [List.map_cons, execute, step, ih]
  simp only [indexProgram, execute_append, indexQueries_eq, indexFill_eq, hs]

theorem indexProgram_events (keys queries : List (List Bool)) (s : State) :
    (execute (indexProgram keys queries) s).2.length = keys.length + queries.length := by
  have reads (qs : List (List Bool)) (s : State) :
      (execute (qs.map (fun k => Instr.indexRead (ConcreteRAM.rank k))) s).2.length =
        qs.length := by
    induction qs generalizing s with
    | nil => rfl
    | cons k ks ih => simp [execute, step, ih]
  have writes (ks : List (List Bool)) (s : State) :
      (execute (ks.map (fun k => Instr.indexWrite (ConcreteRAM.rank k) true)) s).2.length =
        ks.length := by
    induction ks generalizing s with
    | nil => rfl
    | cons k ks ih => simp [execute, step, ih]
  simp only [indexProgram, execute_append, List.length_append, reads, writes]

#print axioms flatChecker_correct
#print axioms indexProgram_eq
#print axioms indexProgram_events


theorem allocateIndex_eq (n : Nat) (s : State) :
    (execute (List.replicate n Instr.indexAlloc) s).1 =
      {s with index := s.index ++ Array.replicate n false} := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [execute, step, ih]
    congr 1
    rw [Array.push_eq_append, Array.append_assoc]
    apply congrArg (s.index ++ ·)
    apply Array.toList_inj.mp
    simp [List.replicate_succ]

theorem allocateIndex_events (n : Nat) (s : State) :
    (execute (List.replicate n Instr.indexAlloc) s).2.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, execute, step, ih]

def edgeProgram (width : Nat) (keys queries : List (List Bool)) : List Instr :=
  List.replicate (2^width) .indexAlloc ++ indexProgram keys queries

theorem edgeProgram_answers (width : Nat) (keys queries : List (List Bool)) :
    (execute (edgeProgram width keys queries) initial).1.stack =
      (queries.map (ConcreteRAM.load (ConcreteRAM.directIndex width keys))).reverse := by
  simp [edgeProgram, execute_append, indexProgram_eq, allocateIndex_eq,
    initial, ConcreteRAM.directIndex]

theorem edgeProgram_events (width : Nat) (keys queries : List (List Bool)) :
    (execute (edgeProgram width keys queries) initial).2.length =
      2^width + keys.length + queries.length := by
  simp [edgeProgram, execute_append, indexProgram_events, allocateIndex_events, Nat.add_assoc]

theorem probes_length (start count : Nat) : (probes start count).length = 2*count := by
  induction count generalizing start with
  | zero => simp [probes]
  | succ n ih => simp [probes, ih]; omega

theorem memberCode_length (x : Nat) (xs : List Nat) :
    (memberCode x xs).length = 3*(xs.length+1) := by
  simp [memberCode, record, probes_length]
  omega

private theorem allExpr_size_le (items : List α) (f : α → Expr) (c : Nat)
    (h : ∀ a ∈ items, (f a).compile.length ≤ c) :
    (allExpr f items).compile.length ≤ 1+items.length*(c+1) := by
  induction items with
  | nil => simp [allExpr, Expr.compile]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [allExpr, Expr.compile, List.length_append, List.length_cons, List.length_nil,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem coverExpr_size (f : CNF) (b : List Nat) :
    (coverExpr f b).compile.length ≤ 1 + cnfCells f*(3*(b.length+1)+2) := by
  induction f with
  | nil => simp [coverExpr, allExpr, Expr.compile, cnfCells]
  | cons c rest ih =>
    have row := allExpr_size_le c (fun l => .member l.1 b) (3*(b.length+1))
      (fun x _ => by simp [Expr.compile, memberCode_length])
    simp only [coverExpr, allExpr, Expr.compile, List.length_append, List.length_cons,
      List.length_nil, cnfCells, Nat.add_mul, Nat.mul_add, Nat.one_mul] at *
    omega

private theorem overlapExpr_size (xs ys allowed : List Nat) :
    (overlapExpr xs ys allowed).compile.length ≤
      1+xs.length*(3*(ys.length+1)+3*(allowed.length+1)+3) := by
  apply allExpr_size_le
  intro v _
  simp [Expr.compile, memberCode_length, Nat.add_assoc]

/-- A uniform quadratic reserve at each node of the flat checker program. -/
theorem tree_program_size (t : Tree) (n : Nat) (h : treeCells t ≤ n) :
    (treeExpr t).compile.length ≤ nodes t * (64*(n+1)^2) := by
  let N := n+1
  have p : 1 ≤ N^2 := Nat.pow_pos (by dsimp [N]; omega)
  change _ ≤ nodes t * (64*N^2)
  induction t with
  | empty =>
    simp only [treeExpr, Expr.compile, List.length_cons, List.length_nil, nodes, Nat.one_mul]
    omega
  | node b f l r il ir =>
    have hl : treeCells l ≤ n := by simp only [treeCells] at h; omega
    have hr : treeCells r ≤ n := by simp only [treeCells] at h; omega
    have bl : (bag l).length ≤ treeCells l := by cases l <;> simp only [bag, treeCells, List.length_nil] <;> omega
    have br : (bag r).length ≤ treeCells r := by cases r <;> simp only [bag, treeCells, List.length_nil] <;> omega
    have sl := support_le_cells l
    have sr := support_le_cells r
    have bel : b.length ≤ n := by simp only [treeCells] at h; omega
    have hf : cnfCells f ≤ n := by simp only [treeCells] at h; omega
    have cover : (coverExpr f b).compile.length ≤ 1+5*N^2 := by
      refine Nat.le_trans (coverExpr_size f b) (Nat.add_le_add_left ?_ 1)
      calc
        _ ≤ N*(5*N) := Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
        _ = _ := by rw [Nat.pow_two]; ac_rfl
    have overlap (xs ys allowed : List Nat)
        (hx : xs.length ≤ n) (hy : ys.length ≤ n) (ha : allowed.length ≤ n) :
        (overlapExpr xs ys allowed).compile.length ≤ 1+9*N^2 := by
      refine Nat.le_trans (overlapExpr_size _ _ _) (Nat.add_le_add_left ?_ 1)
      calc
        _ ≤ N*(9*N) := Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
        _ = _ := by rw [Nat.pow_two]; ac_rfl
    have left := overlap (support l) b (bag l) (by omega) bel (by omega)
    have right := overlap (support r) b (bag r) (by omega) bel (by omega)
    have sibling := overlap (support l) (support r) b (by omega) (by omega) bel
    have ibl := il hl
    have ibr := ir hr
    change _ ≤ nodes (.node b f l r) * (64*N^2)
    simp only [treeExpr, Expr.compile, List.length_append, List.length_cons, List.length_nil,
      nodes, Nat.add_mul, Nat.one_mul] at *
    omega

theorem checker_trace_bound (t : Tree) (n : Nat) (h : treeCells t ≤ n) :
    (flatChecker (treeExpr t).compile).2.length ≤ nodes t * (192*(n+1)^2) := by
  have h₁ := execute_events (treeExpr t).compile initial
  have h₂ := Nat.mul_le_mul_left 3 (tree_program_size t n h)
  change (execute (treeExpr t).compile initial).2.length ≤ _
  refine Nat.le_trans h₁ (Nat.le_trans h₂ ?_)
  have he : 3 * (nodes t * (64 * (n + 1)^2)) = nodes t * ((3*64) * (n+1)^2) := by ac_rfl
  exact Nat.le_of_eq he

#print axioms edgeProgram_answers
#print axioms checker_trace_bound


def indexHeap (shared : List Nat) (keys : List (List Bool)) : Array Bool :=
  (execute (edgeProgram shared.length keys []) initial).1.index

theorem indexHeap_eq (shared : List Nat) (keys : List (List Bool)) :
    indexHeap shared keys = ConcreteRAM.directIndex shared.length keys := by
  simp only [indexHeap, edgeProgram, execute_append, allocateIndex_eq, initial, indexProgram,
    List.map_nil, List.append_nil, indexFill_eq]
  simp [ConcreteRAM.directIndex]

def lookup (heap : Array Bool) (key : List Bool) : Bool :=
  (execute [.indexRead (ConcreteRAM.rank key)] ⟨#[], heap, [], 0, #[]⟩).1.stack.headD false

theorem lookup_eq (heap : Array Bool) (key : List Bool) :
    lookup heap key = ConcreteRAM.load heap key := rfl

def unifiedTable : Tree → List Assignment
  | .empty => rows []
  | .node b f l r =>
    let ls := (bag l).filter (fun x => b.contains x)
    let rs := (bag r).filter (fun x => b.contains x)
    let left := indexHeap ls ((unifiedTable l).map (fun a => ls.map a))
    let right := indexHeap rs ((unifiedTable r).map (fun a => rs.map a))
    (rows b).filter (fun a => readback f a && lookup left (ls.map a) && lookup right (rs.map a))

theorem unifiedTable_eq (t : Tree) : unifiedTable t = indexedTable t := by
  induction t with
  | empty => rfl
  | node b f l r il ir =>
    simp only [unifiedTable, indexedTable, il, ir, indexHeap_eq, lookup_eq,
      ConcreteRAM.directIndex_spec]

/-- Sentinel-prefixed numeral encoder for variable-length clause records. -/
def clauseWord : List Bool → Nat
  | [] => 1
  | b :: rest => 2*clauseWord rest + if b then 1 else 0

private theorem clauseWord_pos (bs : List Bool) : 0 < clauseWord bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [clauseWord] <;> omega

private theorem clauseWord_injective (xs ys : List Bool) (h : clauseWord xs = clauseWord ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hp := clauseWord_pos ys
      cases y <;> simp [clauseWord] at h <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hp := clauseWord_pos xs
      cases x <;> simp [clauseWord] at h <;> omega
    | cons y ys =>
      have he : clauseWord xs = clauseWord ys := by
        cases x <;> cases y <;> simp [clauseWord] at h <;> omega
      have hb : x = y := by cases x <;> cases y <;> simp [clauseWord, he] at h ⊢
      rw [hb, ih _ he]

def clauseID (c : List (Nat × Bool)) : Nat :=
  clauseWord (Encoded.putList Encoded.putLit c)

theorem clauseID_injective (a b : List (Nat × Bool)) (h : clauseID a = clauseID b) :
    a = b := by
  have he := clauseWord_injective _ _ h
  let n := max a.length b.length
  have ha := Encoded.getList_put Encoded.putLit Encoded.getLit a
    (fun l _ => Encoded.getLit_put l) n (Nat.le_max_left _ _) []
  have hb := Encoded.getList_put Encoded.putLit Encoded.getLit b
    (fun l _ => Encoded.getLit_put l) n (Nat.le_max_right _ _) []
  rw [he, hb] at ha
  exact congrArg Prod.fst (Option.some.inj ha).symm

def tallyCode (start count : Nat) (delta : Int) : List Instr :=
  (List.range count).map (fun p => .tally 0 (start+p) delta)

private theorem tally_cons (start n : Nat) (d : Int) :
    tallyCode start (n+1) d = .tally 0 start d :: tallyCode (start+1) n d := by
  simp [tallyCode, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.add_assoc]
  intro a ha
  omega

theorem tally_exec (s : State) (start count : Nat) (x : Nat) (xs : List Nat)
    (data : s.data = (x :: xs).toArray) (pos : Nat) (head : start = pos+1)
    (h : pos+count ≤ xs.length) (d : Int) :
    (execute (tallyCode start count d) s).1.balance =
      s.balance + ((xs.drop pos).take count).count x * d := by
  induction count generalizing s start pos with
  | zero => simp [tallyCode, execute]
  | succ count ih =>
    subst start
    cases hs : xs.drop pos with
    | nil =>
      have h' := List.drop_eq_nil_iff.mp hs
      omega
    | cons v rest =>
      have hp : xs[pos]? = some v := by rw [← List.head?_drop, hs]; rfl
      have hr : xs.drop (pos+1) = rest := by rw [← List.tail_drop, hs]; rfl
      have readEq : (s.data[0]? == s.data[pos+1]?) = (x == v) := by
        rw [data]
        simp [hp]
      rw [tally_cons]
      simp only [execute, step, readEq]
      rw [ih (s := {s with balance := s.balance + if x == v then d else 0})
        (start := pos+1+1) (pos := pos+1) (data := data) (head := rfl) (h := by omega)]
      simp only [hr, List.take_succ_cons, List.count_cons]
      by_cases hv : x = v
      · simp [hv, Int.add_mul]
        ac_rfl
      · simp [hv, Ne.symm hv]


private theorem tally_preserves (start n : Nat) (d : Int) (s : State) :
    (execute (tallyCode start n d) s).1.data = s.data ∧
      (execute (tallyCode start n d) s).1.stack = s.stack := by
  induction n generalizing start s with
  | zero => simp [execute, tallyCode]
  | succ n ih => simp [tally_cons, execute, step, ih]

def countCode (needle : Nat) (left right : List Nat) : List Instr :=
  record needle (left ++ right) ++ [.clearTally] ++
    tallyCode 1 left.length 1 ++ tallyCode (left.length+1) right.length (-1) ++ [.tallyZero]

theorem countCode_exec (x : Nat) (a b : List Nat) (s : State) :
    (execute (countCode x a b) s).1.stack = (a.count x == b.count x) :: s.stack := by
  let base := {s with data := (x :: (a ++ b)).toArray, balance := 0}
  let left := (execute (tallyCode 1 a.length 1) base).1
  let right := (execute (tallyCode (a.length+1) b.length (-1)) left).1
  have hLeft : left.balance = a.count x := by
    have h := tally_exec base 1 a.length x (a++b) rfl 0 rfl (by simp) 1
    simpa [left, base, List.take_append_length] using h
  have leftData : left.data = (x :: (a ++ b)).toArray :=
    (tally_preserves _ _ _ _).1
  have hRight : right.balance = (a.count x : Int) - (b.count x : Int) := by
    have h := tally_exec left (a.length+1) b.length x (a++b) leftData a.length rfl (by simp) (-1)
    simpa [right, hLeft, List.drop_append_length, Int.sub_eq_add_neg] using h
  have hStack : right.stack = s.stack :=
    ((tally_preserves _ _ _ _).2).trans ((tally_preserves _ _ _ _).2)
  simp only [countCode, List.append_assoc, execute_append, record_exec, execute, step]
  change (right.balance == 0) :: right.stack = _
  rw [hRight, hStack]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

def multisetCode (left right : List Nat) : List Instr :=
  .push true :: ((left ++ right).flatMap (fun x => countCode x left right ++ [.band]))

private theorem countsLoop_exec (items left right : List Nat) (s : State) (carry : Bool) (tail : List Bool)
    (h : s.stack = carry :: tail) :
    (execute (items.flatMap (fun x => countCode x left right ++ [.band])) s).1.stack =
      (items.all (fun x => left.count x == right.count x) && carry) :: tail := by
  induction items generalizing s carry with
  | nil => simp [execute, h]
  | cons x xs ih =>
    simp only [List.flatMap_cons, execute_append, execute, step, countCode_exec, h]
    rw [ih _ _ rfl]
    simp [Bool.and_assoc, Bool.and_comm]

theorem multisetCode_exec (left right : List Nat) (s : State) :
    (execute (multisetCode left right) s).1.stack =
      ((left ++ right).all (fun x => left.count x == right.count x)) :: s.stack := by
  simp only [multisetCode, execute, step]
  rw [countsLoop_exec _ _ _ _ _ _ rfl, Bool.and_true]

theorem multisetCode_spec (left right : List Nat) :
    ((execute (multisetCode left right) initial).1.stack.headD false = true) ↔ left.Perm right := by
  rw [multisetCode_exec, List.headD_cons, List.all_eq_true, List.perm_iff_count]
  simp only [beq_iff_eq]
  constructor
  · intro h x
    by_cases hx : x ∈ left ++ right
    · exact h x hx
    · have hl : x ∉ left := fun hm => hx (List.mem_append_left _ hm)
      have hr : x ∉ right := fun hm => hx (List.mem_append_right _ hm)
      rw [List.count_eq_zero_of_not_mem hl, List.count_eq_zero_of_not_mem hr]
  · intro h x _
    exact h x

def checkerWithoutCapCode (f : CNF) (t : Tree) : List Instr :=
  (treeExpr t).compile ++ multisetCode ((formula t).map clauseID) (f.map clauseID) ++ [.band]

theorem checkerWithoutCap_correct (f : CNF) (t : Tree) :
    (flatChecker (checkerWithoutCapCode f t)).1 = (checkTree t && (formula t).isPerm f) := by
  have m : ((formula t).map clauseID ++ f.map clauseID).all
      (fun x => ((formula t).map clauseID).count x == (f.map clauseID).count x) =
      (formula t).isPerm f := by
    apply Bool.eq_iff_iff.mpr
    have hp := multisetCode_spec ((formula t).map clauseID) (f.map clauseID)
    rw [multisetCode_exec] at hp
    simp only [List.headD_cons] at hp
    rw [hp, List.isPerm_iff]
    constructor
    · intro h
      have countMap (xs : CNF) (c : List (Nat × Bool)) :
          (xs.map clauseID).count (clauseID c) = xs.count c := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          have eq : (clauseID x == clauseID c) = (x == c) :=
            Bool.eq_iff_iff.mpr (by
              simp only [beq_iff_eq]
              exact ⟨clauseID_injective _ _, congrArg clauseID⟩)
          simp only [List.map_cons, List.count_cons, ih, eq]
      apply List.perm_iff_count.mpr
      intro c
      simpa only [countMap] using h.count (clauseID c)
    · exact fun h => h.map clauseID
  simp [flatChecker, checkerWithoutCapCode, execute_append, execute, step, multisetCode_exec,
    expr_exec, treeExpr_eval, m, Bool.and_comm]

#print axioms checkerWithoutCap_correct


def checkerCode (f : CNF) (t : Tree) (cap : Nat) : List Instr :=
  checkerWithoutCapCode f t ++
    [.resetData, .allocate (width t), .allocate cap, .readLe 0 1, .band]

theorem checkerCode_correct (f : CNF) (t : Tree) (cap : Nat) :
    (flatChecker (checkerCode f t cap)).1 = checkDecomposition f t cap := by
  have h := checkerWithoutCap_correct f t
  change (execute (checkerWithoutCapCode f t) initial).1.stack.headD false = _ at h
  simp [flatChecker, checkerCode, execute_append, execute, step, checkDecomposition]
  rw [List.headD_eq_head?_getD] at h
  rw [h, Bool.and_comm]

private theorem tallyCode_length (start n : Nat) (d : Int) :
    (tallyCode start n d).length = n := by simp [tallyCode]

private theorem multisetCode_length (a b : List Nat) :
    (multisetCode a b).length = 1+(a.length+b.length)*(2*(a.length+b.length)+5) := by
  have countLen (x : Nat) : (countCode x a b ++ [Instr.band]).length =
      2*(a.length+b.length)+5 := by
    simp only [countCode, record, List.length_append, List.length_cons, List.length_map,
      List.length_nil, tallyCode_length]
    omega
  have size (items : List Nat) :
      (items.flatMap (fun x => countCode x a b ++ [Instr.band])).length =
        items.length*(2*(a.length+b.length)+5) := by
    induction items with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, countLen, ih, List.length_append,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simp only [multisetCode, List.length_cons, size, List.length_append, Nat.add_comm]

private theorem nodeCount_cells (t : Tree) : nodes t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [nodes, treeCells]; omega

theorem full_checker_program_bound (f : CNF) (t : Tree) (n : Nat)
    (hf : cnfCells f ≤ n) (ht : treeCells t ≤ n) :
    (checkerCode f t (width t)).length ≤ 82*(n+1)^3 := by
  let N := n+1
  have hnode : nodes t ≤ N := Nat.le_trans (nodeCount_cells t) (by dsimp [N]; omega)
  have pf := Nat.le_trans (clauseCount_le_cells f) hf
  have pt := Nat.le_trans (clauseCount_le_cells (formula t)) (Nat.le_trans (placedCells_le t) ht)
  have treeBound : (treeExpr t).compile.length ≤ 64*N^3 := by
    refine Nat.le_trans (Nat.le_trans (tree_program_size t n ht)
      (Nat.mul_le_mul_right _ hnode)) ?_
    dsimp [N]
    rw [show 3 = 2+1 by decide, Nat.pow_add, Nat.pow_one]
    exact Nat.le_of_eq (by ac_rfl)
  have permBound : (formula t).length + f.length ≤ 2*N := by dsimp [N]; omega
  have p₂ : ((formula t).length+f.length)*(2*((formula t).length+f.length)+5) ≤ 10*N^2 := by
    calc
      _ ≤ (2*N)*(5*N) := Nat.mul_le_mul permBound (by dsimp [N]; omega)
      _ = _ := by rw [Nat.pow_two]; ac_rfl
  have hp : N^2 ≤ N^3 := Nat.pow_le_pow_right (by dsimp [N]; omega) (by decide)
  have positive : 1 ≤ N^3 := Nat.pow_pos (by dsimp [N]; omega)
  change _ ≤ 82*N^3
  simp only [checkerCode, checkerWithoutCapCode, multisetCode_length, List.length_append,
    List.length_cons, List.length_nil, List.length_map, Nat.zero_add]
  omega

theorem full_checker_trace_bound (f : CNF) (t : Tree) (cap n : Nat)
    (hf : cnfCells f ≤ n) (ht : treeCells t ≤ n) :
    (flatChecker (checkerCode f t cap)).2.length ≤ 246*(n+1)^3 := by
  have size : (checkerCode f t cap).length = (checkerCode f t (width t)).length := by
    simp [checkerCode]
  have h := execute_events (checkerCode f t cap) initial
  rw [size] at h
  exact Nat.le_trans h (by
    simpa [← Nat.mul_assoc] using Nat.mul_le_mul_left 3 (full_checker_program_bound f t n hf ht))

def unifiedCheck (p : Encoded.Packet) (cap : Nat) : Bool :=
  (flatChecker (checkerCode p.cnf p.cert cap)).1

theorem unifiedCheck_eq (p : Encoded.Packet) (cap : Nat) :
    unifiedCheck p cap = checkDecomposition p.cnf p.cert cap := by
  exact checkerCode_correct _ _ _

def unifiedRun (bits : Encoded.Bits) (k : Nat) : Option Bool := do
  let p ← ConcreteRAM.arrayDecode bits
  if unifiedCheck p (Encoded.limitedCap bits p k) then
    some (!(unifiedTable p.cert).isEmpty)
  else none

theorem unifiedRun_eq (bits : Encoded.Bits) (k : Nat) : unifiedRun bits k = Encoded.run bits k := by
  simp only [unifiedRun, ConcreteRAM.arrayDecode_eq, unifiedCheck_eq, unifiedTable_eq,
    Encoded.run, checkedIndexedSAT]

/-- Scheduled event trace for each allocated index, with both queries
    reserved for every candidate, even when a check short-circuits. -/
def indexTrace : Tree → List Event
  | .empty => []
  | .node b _ l r =>
    let ls := (bag l).filter (fun x => b.contains x)
    let rs := (bag r).filter (fun x => b.contains x)
    let side := fun shared child =>
      (execute (edgeProgram shared.length ((unifiedTable child).map (fun a => shared.map a))
        ((rows b).map (fun a => shared.map a))) initial).2
    indexTrace l ++ indexTrace r ++ side ls l ++ side rs r

theorem indexTrace_bound (t : Tree) :
    (indexTrace t).length ≤ ConcreteRAM.finiteSlots t := by
  induction t with
  | empty => simp [indexTrace, ConcreteRAM.finiteSlots, indexedSlots, ConcreteRAM.initSlots]
  | node b f l r il ir =>
    simp only [indexTrace, List.length_append, edgeProgram_events, List.length_map,
      ConcreteRAM.finiteSlots, indexedSlots, ConcreteRAM.initSlots, unifiedTable_eq] at *
    omega

private theorem nodes_le_cells (t : Tree) : nodes t ≤ treeCells t := by
  induction t with
  | empty => decide
  | node b f l r il ir => simp only [nodes, treeCells]; omega

/-- Combined charge for the emitted checker and index events. Packet parsing,
    compiling instruction records, and host row/key operations are outside
    this trace. -/
def emittedWork (bits : Encoded.Bits) (k c : Nat) : Nat :=
  let n := bits.length
  match ConcreteRAM.arrayDecode bits with
  | none => 0
  | some p =>
    (flatChecker (checkerCode p.cnf p.cert (Encoded.limitedCap bits p k))).2.length * (c*(n+1)) +
      if unifiedCheck p (Encoded.limitedCap bits p k) then
        (indexTrace p.cert).length * (c*(n+1)^3)
      else 0

theorem emitted_work_bound (bits : Encoded.Bits) (k c : Nat) :
    emittedWork bits k c ≤ 254*c*(bits.length+1)^(k+4) := by
  let n := bits.length
  let D := (n+1)^(k+4)
  unfold emittedWork
  rw [ConcreteRAM.arrayDecode_eq]
  cases hd : Encoded.decode bits with
  | none => exact Nat.zero_le _
  | some p =>
    have enc := congrArg List.length (Encoded.decode_canonical bits p hd)
    simp only [Encoded.encode, List.length_append] at enc
    have ht : treeCells p.cert ≤ n := by
      have h := Encoded.treeBits_ge p.cert
      omega
    have hn : nodes p.cert ≤ n+1 := by have h := nodes_le_cells p.cert; omega
    have hf : cnfCells p.cnf ≤ n := by
      have h := Encoded.cnfBits_ge p.cnf
      omega
    have checker :
        (flatChecker (checkerCode p.cnf p.cert (Encoded.limitedCap bits p k))).2.length *
          (c*(n+1)) ≤ 246*c*D := by
      calc
        _ ≤ (246*(n+1)^3)*(c*(n+1)) :=
          Nat.mul_le_mul_right _ (full_checker_trace_bound _ _ _ n hf ht)
        _ = 246*c*(n+1)^4 := by
          rw [show 4 = 3+1 by decide, Nat.pow_add, Nat.pow_one]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have index :
        (if unifiedCheck p (Encoded.limitedCap bits p k) then
            (indexTrace p.cert).length * (c*(n+1)^3) else 0) ≤ 8*c*D := by
      split
      next ok =>
        rw [unifiedCheck_eq] at ok
        have w := ((checkDecomposition_spec _ _ _).mp ok).2.2
        exact Nat.le_trans (Nat.mul_le_mul_right _ (indexTrace_bound _))
          (ConcreteRAM.finite_log_cost _ n k c hn
            (Nat.le_trans w (Nat.min_le_right _ _)))
      next _ => exact Nat.zero_le _
    change _ + _ ≤ 254*c*D
    have total := Nat.add_le_add checker index
    rw [← Nat.add_mul, ← Nat.add_mul] at total
    exact total

#print axioms unifiedRun_eq
#print axioms emitted_work_bound


end SatLogWidth.UnifiedRAM
