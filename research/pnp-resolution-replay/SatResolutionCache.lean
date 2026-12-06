import Std

namespace SatResolutionCache

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev CNF := List Clause

def renameClause (r : Nat → Nat) (c : Clause) : Clause :=
  c.map fun l => (r l.1, l.2)

/-- Tree resolution with weakening fused into the input rule. The index counts
    inference nodes. A clause is interpreted as a disjunction of its members. -/
inductive Derives (f : CNF) : Nat → Clause → Prop
  | input {d c : Clause} :
      d ∈ f → d ⊆ c → Derives f 1 c
  | weaken {n : Nat} {d c : Clause} :
      Derives f n d → d ⊆ c → Derives f (n + 1) c
  | resolve {m n v : Nat} {a b : Clause} :
      Derives f m ((v, true) :: a) →
      Derives f n ((v, false) :: b) →
      Derives f (m + n + 1) (a ++ b)

private theorem rename_subset (r : Nat → Nat) {a b : Clause} (h : a ⊆ b) :
    renameClause r a ⊆ renameClause r b := by
  intro l hl
  obtain ⟨preimage, member, rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨preimage, h member, rfl⟩

/-- Each renamed input clause can be justified by a subsuming current clause.
    Non-injective renaming preserves the rule, including tautological lines. -/
theorem transport {cached current : CNF} {n : Nat} {c : Clause}
    (r : Nat → Nat)
    (covers : ∀ d ∈ cached, ∃ e ∈ current, e ⊆ renameClause r d)
    (proof : Derives cached n c) :
    Derives current n (renameClause r c) := by
  induction proof with
  | input member sub =>
      obtain ⟨e, he, covered⟩ := covers _ member
      exact .input he (fun _ hl => rename_subset r sub (covered hl))
  | weaken _ sub ih => exact .weaken ih (rename_subset r sub)
  | resolve _ _ left right =>
      simpa only [renameClause, List.map_append] using Derives.resolve left right

theorem transport_refutation {cached current : CNF} {n : Nat}
    (r : Nat → Nat)
    (covers : ∀ d ∈ cached, ∃ e ∈ current, e ⊆ renameClause r d)
    (refutation : Derives cached n []) :
    Derives current n [] :=
  transport r covers refutation

/-- If each residual input clause follows from an original input clause after
    restoring literals in the guard, a residual proof lifts under that guard. -/
theorem liftGuard {residual original : CNF} (guard : Clause)
    (covers : ∀ d ∈ residual, ∃ e ∈ original, e ⊆ d ++ guard)
    {n : Nat} {c : Clause} (proof : Derives residual n c) :
    ∃ k ≤ 2 * n, Derives original k (c ++ guard) := by
  induction proof with
  | input member sub =>
      obtain ⟨e, he, covered⟩ := covers _ member
      refine ⟨1, by omega, .input he ?_⟩
      intro l hl
      rcases List.mem_append.mp (covered hl) with hd | hg
      · exact List.mem_append.mpr (.inl (sub hd))
      · exact List.mem_append.mpr (.inr hg)
  | @weaken n d c _ sub ih =>
      obtain ⟨k, hk, p⟩ := ih
      refine ⟨k + 1, by omega, .weaken p ?_⟩
      intro l hl
      rcases List.mem_append.mp hl with hd | hg
      · exact List.mem_append.mpr (.inl (sub hd))
      · exact List.mem_append.mpr (.inr hg)
  | @resolve m n v a b _ _ left right =>
      obtain ⟨j, hj, p⟩ := left
      obtain ⟨k, hk, q⟩ := right
      refine ⟨j + k + 1 + 1, by omega, .weaken (.resolve p q) ?_⟩
      intro l hl
      change l ∈ (a ++ guard) ++ (b ++ guard) at hl
      rcases List.mem_append.mp hl with h | h
      · rcases List.mem_append.mp h with ha | hg
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ha)))
        · exact List.mem_append.mpr (.inr hg)
      · rcases List.mem_append.mp h with hb | hg
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hb)))
        · exact List.mem_append.mpr (.inr hg)

theorem liftRefutation {residual original : CNF} (guard : Clause)
    (covers : ∀ d ∈ residual, ∃ e ∈ original, e ⊆ d ++ guard)
    {n : Nat} (proof : Derives residual n []) :
    ∃ k ≤ 2 * n, Derives original k guard := by
  simpa using liftGuard guard covers proof

def restrict (assigned value : Nat → Bool) (f : CNF) : CNF :=
  (f.filter fun c => !c.any (fun l => assigned l.1 && (value l.1 == l.2))).map
    fun c => c.filter (fun l => !assigned l.1)

theorem restrict_covered (f : CNF) (assigned value : Nat → Bool)
    (guard : Clause)
    (containsFalse : ∀ l : Literal, assigned l.1 = true →
      value l.1 ≠ l.2 → l ∈ guard)
    {d : Clause} (hd : d ∈ restrict assigned value f) :
    ∃ e ∈ f, e ⊆ d ++ guard := by
  obtain ⟨e, survivor, rfl⟩ := List.mem_map.mp hd
  obtain ⟨he, live⟩ := List.mem_filter.mp survivor
  refine ⟨e, he, ?_⟩
  intro l hl
  cases h : assigned l.1
  · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hl, by simp [h]⟩))
  · apply List.mem_append.mpr
    right
    apply containsFalse l h
    intro eq
    have hit : e.any (fun t => assigned t.1 && (value t.1 == t.2)) = true :=
      List.any_eq_true.mpr ⟨l, hl, by simp [h, eq]⟩
    simp [hit] at live

/-- A false-literal guard for the assignment discharges a residual refutation. -/
theorem liftRestrictedRefutation (f : CNF) (assigned value : Nat → Bool)
    (guard : Clause)
    (containsFalse : ∀ l : Literal, assigned l.1 = true →
      value l.1 ≠ l.2 → l ∈ guard)
    {n : Nat} (proof : Derives (restrict assigned value f) n []) :
    ∃ k ≤ 2 * n, Derives f k guard :=
  liftRefutation guard (fun _ => restrict_covered f assigned value guard containsFalse) proof

/-- A renamed cache hit supplies a guarded clause in the original proof. -/
theorem learnFromCache (f cached : CNF) (assigned value : Nat → Bool)
    (guard : Clause) (r : Nat → Nat)
    (containsFalse : ∀ l : Literal, assigned l.1 = true →
      value l.1 ≠ l.2 → l ∈ guard)
    (covers : ∀ d ∈ cached,
      ∃ e ∈ restrict assigned value f, e ⊆ renameClause r d)
    {n : Nat} (refutation : Derives cached n []) :
    ∃ k ≤ 2 * n, Derives f k guard :=
  liftRestrictedRefutation f assigned value guard containsFalse
    (transport_refutation r covers refutation)

/-- Two refuted restrictions on complementary assignments can be joined. -/
theorem splitRefutation (f : CNF) (v : Nat) {m n : Nat}
    (positive : Derives (restrict (· == v) (fun _ => true) f) m [])
    (negative : Derives (restrict (· == v) (fun _ => false) f) n []) :
    ∃ k ≤ 2 * (m + n) + 1, Derives f k [] := by
  obtain ⟨j, hj, p⟩ := liftRestrictedRefutation f (· == v)
    (fun _ => false) [(v, true)] (by
      intro ⟨x, b⟩ hx hb
      simp at hx
      cases b <;> simp_all) negative
  obtain ⟨k, hk, q⟩ := liftRestrictedRefutation f (· == v)
    (fun _ => true) [(v, false)] (by
      intro ⟨x, b⟩ hx hb
      simp at hx
      cases b <;> simp_all) positive
  exact ⟨j + k + 1, by omega, .resolve p q⟩

/-- Expand a proof whose inputs already have proofs of cost at most budget.
    Distinct uses are charged separately, as required for tree resolution. -/
theorem expandInputs {base intermediate : CNF} (budget : Nat)
    (inputs : ∀ d ∈ intermediate, ∃ k ≤ budget, Derives base k d)
    {n : Nat} {c : Clause} (proof : Derives intermediate n c) :
    ∃ k ≤ (budget + 1) * n, Derives base k c := by
  induction proof with
  | input member sub =>
      obtain ⟨k, hk, p⟩ := inputs _ member
      exact ⟨k + 1, by simpa using Nat.succ_le_succ hk, .weaken p sub⟩
  | @weaken n d c _ sub ih =>
      obtain ⟨k, hk, p⟩ := ih
      refine ⟨k + 1, ?_, .weaken p sub⟩
      rw [Nat.mul_succ]
      omega
  | @resolve m n v a b _ _ left right =>
      obtain ⟨j, hj, p⟩ := left
      obtain ⟨k, hk, q⟩ := right
      refine ⟨j + k + 1, ?_, .resolve p q⟩
      rw [Nat.mul_succ, Nat.mul_add]
      omega

/-- Charge a local cache proof together with the cost of expanding any earlier
    learned clauses used as inputs to the current search state. -/
theorem expandCache {base current cached : CNF} (budget : Nat)
    (inputs : ∀ d ∈ current, ∃ k ≤ budget, Derives base k d)
    (assigned value : Nat → Bool) (guard : Clause) (r : Nat → Nat)
    (containsFalse : ∀ l : Literal, assigned l.1 = true →
      value l.1 ≠ l.2 → l ∈ guard)
    (covers : ∀ d ∈ cached,
      ∃ e ∈ restrict assigned value current, e ⊆ renameClause r d)
    {n : Nat} (refutation : Derives cached n []) :
    ∃ k ≤ (budget + 1) * (2 * n), Derives base k guard := by
  obtain ⟨j, hj, p⟩ :=
    learnFromCache current cached assigned value guard r containsFalse covers refutation
  obtain ⟨k, hk, q⟩ := expandInputs budget inputs p
  exact ⟨k, Nat.le_trans hk (Nat.mul_le_mul_left _ hj), q⟩

#print axioms transport_refutation
#print axioms liftRefutation
#print axioms splitRefutation
#print axioms learnFromCache
#print axioms expandCache

end SatResolutionCache
