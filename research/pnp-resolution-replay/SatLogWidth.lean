import Std

namespace SatLogWidth

abbrev Assignment := Nat → Bool
abbrev CNF := List (List (Nat × Bool))

def agrees (bag : List Nat) (a b : Assignment) : Prop :=
  ∀ v ∈ bag, a v = b v

def holds (f : CNF) (a : Assignment) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

def readback (f : CNF) (a : Assignment) : Bool :=
  f.all (fun c => c.any (fun l => a l.1 == l.2))

theorem readback_spec (f : CNF) (a : Assignment) : readback f a = true ↔ holds f a := by
  simp [readback, holds, List.all_eq_true, List.any_eq_true]

def rows : List Nat → List Assignment
  | [] => [fun _ => false]
  | v :: bag => (rows bag).flatMap fun a =>
      [fun u => if u == v then false else a u,
       fun u => if u == v then true else a u]

private theorem sum_twos (xs : List Assignment) :
    (xs.map (fun _ => 2)).sum = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem rows_length (bag : List Nat) : (rows bag).length = 2 ^ bag.length := by
  induction bag with
  | nil => rfl
  | cons v bag ih =>
    change ((rows bag).flatMap _).length = 2 ^ (bag.length + 1)
    rw [List.length_flatMap]
    change ((rows bag).map (fun _ => 2)).sum = _
    rw [sum_twos, ih, Nat.pow_succ]

theorem rows_cover (bag : List Nat) (a : Assignment) :
    ∃ b ∈ rows bag, agrees bag a b := by
  induction bag with
  | nil => exact ⟨fun _ => false, by simp [rows], by simp [agrees]⟩
  | cons v bag ih =>
    obtain ⟨b, hb, h⟩ := ih
    refine ⟨fun u => if u == v then a v else b u, ?_, ?_⟩
    · simp only [rows, List.mem_flatMap]
      exact ⟨b, hb, by cases a v <;> simp⟩
    · intro u hu
      by_cases e : u = v
      · subst u
        simp
      · exact (h u ((List.mem_cons.mp hu).resolve_left e)).trans (by simp [e])

inductive Tree where
  | empty
  | node (bag : List Nat) (localCNF : CNF) (left right : Tree)

def bag : Tree → List Nat
  | .empty => []
  | .node b _ _ _ => b

def support : Tree → List Nat
  | .empty => []
  | .node b _ l r => b ++ support l ++ support r

def formula : Tree → CNF
  | .empty => []
  | .node _ f l r => f ++ formula l ++ formula r

def covered (f : CNF) (b : List Nat) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ b

/-- Each clause is assigned to a containing bag. For each child edge, every
    variable shared by the child's subtree and the rest at this node is in
    both incident bags. These are the local separator conditions of a rooted
    tree decomposition. -/
def valid : Tree → Prop
  | .empty => True
  | .node b f l r => covered f b ∧ valid l ∧ valid r ∧
      (∀ v ∈ support l, v ∈ b → v ∈ bag l) ∧
      (∀ v ∈ support r, v ∈ b → v ∈ bag r) ∧
      (∀ v ∈ support l, v ∈ support r → v ∈ b)

def compatible (parent child : List Nat) (a b : Assignment) : Bool :=
  child.all (fun v => !parent.contains v || (a v == b v))

theorem compatible_spec (parent child : List Nat) (a b : Assignment) :
    compatible parent child a b = true ↔ ∀ v ∈ child, v ∈ parent → a v = b v := by
  simp [compatible, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro h v hv hp
    exact (h v hv).resolve_left (by simpa using hp)
  · intro h v hv
    by_cases hp : v ∈ parent
    · exact Or.inr (h v hv hp)
    · exact Or.inl (by simpa using hp)

def table : Tree → List Assignment
  | .empty => rows []
  | .node b f l r =>
    let left := table l
    let right := table r
    (rows b).filter fun a =>
      readback f a && left.any (compatible b (bag l) a) &&
        right.any (compatible b (bag r) a)

def extendible (t : Tree) (a : Assignment) : Prop :=
  ∃ m, agrees (bag t) a m ∧ holds (formula t) m

def key (t : Tree) (a : Assignment) : List Bool := (bag t).map a

private theorem agrees_of_map_eq (b : List Nat) (a m : Assignment)
    (h : b.map a = b.map m) : agrees b a m := by
  induction b with
  | nil => simp [agrees]
  | cons v b ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact ih h.2 u hu

/-- The outer index is the fixed tree node. Equal Boolean keys can reuse
    its table result for every assignment with that key. -/
theorem key_sound (t : Tree) (a b : Assignment) (h : key t a = key t b) :
    extendible t a ↔ extendible t b := by
  have agree := agrees_of_map_eq (bag t) a b h
  constructor <;> rintro ⟨m, hm, hf⟩ <;> refine ⟨m, ?_, hf⟩
  · intro v hv
    exact (agree v hv).symm.trans (hm v hv)
  · intro v hv
    exact (agree v hv).trans (hm v hv)

private theorem formula_covered (t : Tree) (ht : valid t) :
    covered (formula t) (support t) := by
  induction t with
  | empty => simp [covered, formula]
  | node b f l r il ir =>
    obtain ⟨hf, hl, hr, _, _, _⟩ := ht
    intro c hc lit hv
    simp only [formula, List.mem_append] at hc
    simp only [support, List.mem_append]
    rcases hc with (h | h) | h
    · exact Or.inl (Or.inl (hf c h lit hv))
    · exact Or.inl (Or.inr (il hl c h lit hv))
    · exact Or.inr (ir hr c h lit hv)

private theorem holds_transport {f : CNF} {b : List Nat} {a m : Assignment}
    (hf : covered f b) (ha : holds f a) (h : agrees b a m) : holds f m := by
  intro c hc
  obtain ⟨lit, hv, he⟩ := ha c hc
  exact ⟨lit, hv, (h lit.1 (hf c hc lit hv)).symm.trans he⟩

theorem table_spec (t : Tree) (ht : valid t) (a : Assignment) :
    (∃ q ∈ table t, agrees (bag t) a q) ↔ extendible t a := by
  induction t generalizing a with
  | empty =>
    simp [table, rows, extendible, bag, agrees, formula, holds]
  | node b f l r il ir =>
    obtain ⟨hf, hl, hr, sepL, sepR, sep⟩ := ht
    change (∃ q ∈ table (.node b f l r), agrees b a q) ↔
      ∃ m, agrees b a m ∧ holds (f ++ formula l ++ formula r) m
    constructor
    · rintro ⟨q, hq, haq⟩
      simp only [table, List.mem_filter, Bool.and_eq_true, List.any_eq_true] at hq
      obtain ⟨_, ⟨hlocal, ql, hql, cl⟩, qr, hqr, cr⟩ := hq
      obtain ⟨ml, hml, hfl⟩ := (il hl ql).mp ⟨ql, hql, fun _ _ => rfl⟩
      obtain ⟨mr, hmr, hfr⟩ := (ir hr qr).mp ⟨qr, hqr, fun _ _ => rfl⟩
      have leftAgree (v : Nat) (hv : v ∈ support l) (hb : v ∈ b) : q v = ml v :=
        ((compatible_spec _ _ _ _).mp cl v (sepL v hv hb) hb).trans (hml v (sepL v hv hb))
      have rightAgree (v : Nat) (hv : v ∈ support r) (hb : v ∈ b) : q v = mr v :=
        ((compatible_spec _ _ _ _).mp cr v (sepR v hv hb) hb).trans (hmr v (sepR v hv hb))
      let m : Assignment := fun v => if v ∈ b then q v else if v ∈ support l then ml v else mr v
      refine ⟨m, fun v hv => (haq v hv).trans (by simp [m, hv]), ?_⟩
      have fOk := holds_transport hf ((readback_spec f q).mp hlocal)
        (m := m) (fun v hv => by simp [m, hv])
      have lOk := holds_transport (formula_covered l hl) hfl (m := m) (by
        intro v hv
        by_cases hb : v ∈ b
        · simpa [m, hb] using (leftAgree v hv hb).symm
        · simp [m, hb, hv])
      have rOk := holds_transport (formula_covered r hr) hfr (m := m) (by
        intro v hv
        by_cases hb : v ∈ b
        · simpa [m, hb] using (rightAgree v hv hb).symm
        · have hn : v ∉ support l := fun h => hb (sep v h hv)
          simp [m, hb, hn])
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (h | h) | h
      · exact fOk c h
      · exact lOk c h
      · exact rOk c h
    · rintro ⟨m, ham, hm⟩
      obtain ⟨q, hq, hmq⟩ := rows_cover b m
      have hlm : holds (formula l) m := fun c h => hm c (by simp [h])
      have hrm : holds (formula r) m := fun c h => hm c (by simp [h])
      obtain ⟨ql, hql, hml⟩ := (il hl m).mpr ⟨m, fun _ _ => rfl, hlm⟩
      obtain ⟨qr, hqr, hmr⟩ := (ir hr m).mpr ⟨m, fun _ _ => rfl, hrm⟩
      refine ⟨q, ?_, fun v hv => (ham v hv).trans (hmq v hv)⟩
      simp only [table, List.mem_filter, Bool.and_eq_true, List.any_eq_true]
      refine ⟨hq, ⟨(readback_spec f q).mpr
        (holds_transport hf (fun c h => hm c (by simp [h])) hmq), ql, hql, ?_⟩, qr, hqr, ?_⟩
      · exact (compatible_spec _ _ _ _).mpr fun v hc hb => (hmq v hb).symm.trans (hml v hc)
      · exact (compatible_spec _ _ _ _).mpr fun v hc hb => (hmq v hb).symm.trans (hmr v hc)

def decideSAT (t : Tree) : Bool := !(table t).isEmpty

theorem decideSAT_spec (t : Tree) (ht : valid t) :
    decideSAT t = true ↔ ∃ m, holds (formula t) m := by
  constructor
  · intro h
    have existsRow : ∃ q, q ∈ table t := by
      cases he : table t with
      | nil => simp [decideSAT, he] at h
      | cons q qs => exact ⟨q, by simp⟩
    obtain ⟨q, hq⟩ := existsRow
    obtain ⟨m, _, hm⟩ := (table_spec t ht q).mp ⟨q, hq, fun _ _ => rfl⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    obtain ⟨q, hq, _⟩ := (table_spec t ht m).mpr ⟨m, fun _ _ => rfl, hm⟩
    cases he : table t with
    | nil => simp [he] at hq
    | cons => simp [decideSAT, he]

theorem table_length_le (t : Tree) : (table t).length ≤ 2 ^ (bag t).length := by
  cases t with
  | empty => decide
  | node b f l r =>
    rw [show (bag (.node b f l r)).length = b.length from rfl, ← rows_length b]
    exact List.length_filter_le _ _

def nodes : Tree → Nat
  | .empty => 1
  | .node _ _ l r => nodes l + nodes r + 1

def width : Tree → Nat
  | .empty => 0
  | .node b _ l r => max b.length (max (width l) (width r))

/-- Work slots reserve one slot per candidate row, one per candidate and
    possible child-row comparison on each side, and one for node overhead.
    Child tables are constructed once and reused. -/
def slots (t : Tree) : Nat :=
  match t with
  | .empty => 1
  | .node b _ l r =>
    let candidates := (rows b).length
    slots l + slots r + (1 + candidates + candidates * (table l).length +
      candidates * (table r).length)

theorem slots_le (t : Tree) (w : Nat) (hw : width t ≤ w) :
    slots t ≤ nodes t * (4 * (2 ^ w * 2 ^ w)) := by
  let B := 2 ^ w
  have bpos : 1 ≤ B := Nat.pow_pos (by decide)
  have one_le_pair : 1 ≤ B * B := by
    simpa using Nat.mul_le_mul bpos bpos
  have b_le_pair : B ≤ B * B := by
    simpa using Nat.mul_le_mul_left B bpos
  change slots t ≤ nodes t * (4 * (B * B))
  induction t with
  | empty => simpa [slots, nodes] using (show 1 ≤ 4 * (B * B) by omega)
  | node b f l r il ir =>
    simp only [width, Nat.max_le] at hw
    have hb : (rows b).length ≤ B :=
      by rw [rows_length]; exact Nat.pow_le_pow_right (by decide) hw.1
    have hl : (table l).length ≤ B :=
      Nat.le_trans (table_length_le l) (Nat.pow_le_pow_right (by decide) (by
        cases l <;> simp_all [width, bag] <;> omega))
    have hr : (table r).length ≤ B :=
      Nat.le_trans (table_length_le r) (Nat.pow_le_pow_right (by decide) (by
        cases r <;> simp_all [width, bag] <;> omega))
    have lp := Nat.mul_le_mul hb hl
    have rp := Nat.mul_le_mul hb hr
    have cost : 1 + (rows b).length + (rows b).length * (table l).length +
        (rows b).length * (table r).length ≤ 4 * (B * B) := by omega
    simp only [slots, nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add (il hw.2.1) (ir hw.2.2)) cost

/-- A charged list-scan model. For encoded size at most n, a slot can be
    charged c*(n+1)^3 bit operations. This covers building bounded-depth row
    lookup closures, scanning a local formula, scanning a child bag against
    its parent, and comparing identifiers of at most n bits. The model does
    not measure Lean compiler or runtime overhead. -/
def chargedWork (t : Tree) (n c : Nat) : Nat :=
  slots t * (c * (n + 1)^3)

theorem log_width_work (t : Tree) (n k c : Nat)
    (hn : nodes t ≤ n + 1) (hw : width t ≤ k * (n + 1).log2) :
    chargedWork t n c ≤ 4 * c * (n + 1)^(2*k + 4) := by
  have hb : 2 ^ width t ≤ (n + 1)^k := by
    calc
      2 ^ width t ≤ 2 ^ (k * (n+1).log2) := Nat.pow_le_pow_right (by decide) hw
      _ = (2 ^ (n+1).log2)^k := by rw [Nat.mul_comm k, Nat.pow_mul]
      _ ≤ (n+1)^k := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  unfold chargedWork
  calc
    _ ≤ (nodes t * (4 * (2 ^ width t * 2 ^ width t))) * (c * (n+1)^3) :=
      Nat.mul_le_mul_right _ (slots_le t (width t) (Nat.le_refl _))
    _ ≤ ((n+1) * (4 * ((n+1)^k * (n+1)^k))) * (c * (n+1)^3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)))
    _ = _ := by
      have exponent : 2*k + 4 = k + k + 3 + 1 := by omega
      rw [exponent, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      ac_rfl

-- Two sibling clauses share variable 1 through the root bag.
def exampleTree (value : Bool) : Tree :=
  .node [1] [] (.node [1] [[(1, true)]] .empty .empty)
    (.node [1] [[(1, value)]] .empty .empty)

example (value : Bool) : valid (exampleTree value) := by
  cases value <;> simp [exampleTree, valid, covered, support, bag]

example : decideSAT (exampleTree true) = true := by decide
example : decideSAT (exampleTree false) = false := by decide

#print axioms key_sound
#print axioms table_spec
#print axioms decideSAT_spec
#print axioms log_width_work

end SatLogWidth
