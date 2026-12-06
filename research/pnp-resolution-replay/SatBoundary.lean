import Std

namespace SatBoundary

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

def boundary (f : CNF) (assigned : Nat → Bool) (v : Nat) : Prop :=
  assigned v = true ∧
    ∃ c ∈ f, (∃ l ∈ c, l.1 = v) ∧ ∃ u ∈ c, assigned u.1 = false

def restrictClause (assigned : Nat → Bool) (a : Assignment) (c : Clause) :
    Option Clause :=
  if c.any (fun l => assigned l.1 && (a l.1 == l.2)) then none
  else some (c.filter (fun l => !assigned l.1))

def residual (f : CNF) (assigned : Nat → Bool) (a : Assignment) : CNF :=
  f.filterMap (restrictClause assigned a)

def survives (f : CNF) (assigned : Nat → Bool) (a : Assignment) : Prop :=
  ∀ c ∈ f, (∀ l ∈ c, assigned l.1 = true) →
    c.any (fun l => assigned l.1 && (a l.1 == l.2)) = true

private theorem filterMap_eq_of_agree {α β : Type} (xs : List α)
    (f g : α → Option β) (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filterMap_cons, head, tail]

private theorem any_eq_of_agree {α : Type} (xs : List α)
    (f g : α → Bool) (h : ∀ x ∈ xs, f x = g x) :
    xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.any_cons, head, tail]

/-- The residual depends only on the assigned variables in mixed clauses,
    provided all fully assigned clauses are already satisfied. -/
theorem residual_eq_of_agree_on_boundary
    (f : CNF) (assigned : Nat → Bool) (a b : Assignment)
    (ha : survives f assigned a) (hb : survives f assigned b)
    (agree : ∀ v, boundary f assigned v → a v = b v) :
    residual f assigned a = residual f assigned b := by
  unfold residual
  apply filterMap_eq_of_agree
  intro c hc
  unfold restrictClause
  by_cases h : ∃ u ∈ c, assigned u.1 = false
  · have eq : c.any (fun l => assigned l.1 && (a l.1 == l.2)) =
        c.any (fun l => assigned l.1 && (b l.1 == l.2)) := by
      apply any_eq_of_agree
      intro l hl
      cases has : assigned l.1
      · simp
      · have hab := agree l.1 ⟨has, c, hc, ⟨l, hl, rfl⟩, h⟩
        simp [hab]
    rw [eq]
  · have full : ∀ l ∈ c, assigned l.1 = true := by
      intro l hl
      cases has : assigned l.1
      · exact False.elim (h ⟨l, hl, has⟩)
      · rfl
    simp [ha c hc full, hb c hc full]

#print axioms residual_eq_of_agree_on_boundary

end SatBoundary

namespace SatBoundary.SharedVariableExample

-- Variable IDs are z = 0, x₁ = 1, y₁ = 2, x₂ = 3, y₂ = 4.
def formula : CNF :=
  [[(1, false), (2, true), (0, true)],
   [(1, true), (2, false), (0, true)],
   [(3, false), (4, true), (0, true)],
   [(3, true), (4, false), (0, true)]]

def secondPair : CNF := [[(3, false), (4, true)], [(3, true), (4, false)]]

def assignedThrough (last : Nat) : Nat → Bool := fun v => v <= last

def values (z x y : Bool) : Assignment
  | 0 => z
  | 1 => x
  | 2 => y
  | _ => false

theorem z_true :
    residual formula (assignedThrough 0) (values true false false) = [] := by decide

theorem z_false :
    residual formula (assignedThrough 0) (values false false false) =
      [[(1, false), (2, true)], [(1, true), (2, false)]] ++ secondPair := by decide

theorem x_false :
    residual formula (assignedThrough 1) (values false false false) =
      [[(2, false)]] ++ secondPair := by decide

theorem x_true :
    residual formula (assignedThrough 1) (values false true false) =
      [[(2, true)]] ++ secondPair := by decide

theorem matching_pair_merges (b : Bool) :
    residual formula (assignedThrough 2) (values false b b) = secondPair := by
  cases b <;> decide

theorem mismatching_pair_is_contradictory (b : Bool) :
    [] ∈ residual formula (assignedThrough 2) (values false b (!b)) := by
  cases b <;> decide

#print axioms matching_pair_merges
#print axioms mismatching_pair_is_contradictory

end SatBoundary.SharedVariableExample

namespace SatBoundary.SharedVariableFamily

/-- With z fixed to false, pair i uses variables 2*i+1 and 2*i+2.
    Variable 0 is reserved for z in the original formula. -/
def pair (i : Nat) : CNF :=
  [[(2*i+1, false), (2*i+2, true)], [(2*i+1, true), (2*i+2, false)]]

def pairs (start : Nat) : Nat → CNF
  | 0 => []
  | m+1 => pair start ++ pairs (start+1) m

def gated (m : Nat) : CNF := (pairs 0 m).map (fun c => (0, true) :: c)

private theorem pair_vars (start m : Nat) :
    ∀ c ∈ pairs start m, ∀ l ∈ c, 2*start < l.1 := by
  induction m generalizing start with
  | zero => simp [pairs]
  | succ m ih =>
    intro c hc l hl
    simp only [pairs, List.mem_append] at hc
    rcases hc with hc | hc
    · simp [pair] at hc
      rcases hc with rfl | rfl <;> simp at hl <;>
        rcases hl with rfl | rfl <;> simp <;> omega
    · have h := ih (start+1) c hc l hl
      omega

private theorem restrict_none_assigned (mask : Nat → Bool) (a : Assignment)
    (c : Clause) (h : ∀ l ∈ c, mask l.1 = false) :
    restrictClause mask a c = some c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have ht := ih (fun u hu => h u (by simp [hu]))
    have hh := h l (by simp)
    unfold restrictClause at ht ⊢
    split at ht
    · contradiction
    · rename_i hn
      simp [hh, hn, Option.some.inj ht]

private theorem filterMap_eq_self {f : Clause → Option Clause} (cs : CNF)
    (h : ∀ c ∈ cs, f c = some c) : cs.filterMap f = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [h c (by simp), ih (fun d hd => h d (by simp [hd]))]

theorem ungate (m : Nat) (z : Bool) :
    residual (gated m) (fun v => v == 0) (fun _ => z) =
      if z then [] else pairs 0 m := by
  cases z
  · unfold gated residual
    rw [List.filterMap_map]
    apply filterMap_eq_self
    intro c hc
    change restrictClause (fun v => v == 0) (fun _ => false) ((0, true) :: c) = some c
    have h := restrict_none_assigned (fun v => v == 0) (fun _ => false) c
      (fun l hl => by have := pair_vars 0 m c hc l hl; simp; omega)
    unfold restrictClause at h ⊢
    split at h
    · contradiction
    · rename_i hn
      have hz : (0, false) ∉ c := by
        intro hz
        have hp := pair_vars 0 m c hc (0, false) hz
        simp at hp
      simpa [hn, hz] using h
  · unfold gated residual
    rw [List.filterMap_map]
    simp [Function.comp_def, restrictClause]

def pairMask (i v : Nat) : Bool := (v == 2*i+1) || (v == 2*i+2)
def pairAssignment (i : Nat) (x y : Bool) (v : Nat) : Bool :=
  if v == 2*i+1 then x else y

theorem pair_step (i m : Nat) (x y : Bool) :
    residual (pairs i (m+1)) (pairMask i) (pairAssignment i x y) =
      (if x == y then [] else [[]]) ++ pairs (i+1) m := by
  have tail :
      (pairs (i+1) m).filterMap (restrictClause (pairMask i) (pairAssignment i x y)) =
        pairs (i+1) m := by
    apply filterMap_eq_self
    intro c hc
    apply restrict_none_assigned
    intro l hl
    have h := pair_vars (i+1) m c hc l hl
    have h1 : l.1 ≠ 2*i+1 := by omega
    have h2 : l.1 ≠ 2*i+2 := by omega
    simp [pairMask, h1, h2]
  cases x <;> cases y <;>
    simp [residual, pairs, tail, pair, pairMask, pairAssignment, restrictClause ]

/-- Count the generated tasks in the schedule certified by pair_step:
    two x children, four y children, then one shared continuation. -/
def pairTasks : Nat → Nat
  | 0 => 0
  | m+1 => 2 + 4 + pairTasks m

/-- Includes the root and both z branches, even if z=true already settles SAT. -/
theorem total_tasks (m : Nat) : 3 + pairTasks m = 6*m + 3 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pairTasks]; omega

#print axioms ungate
#print axioms pair_step
#print axioms total_tasks

end SatBoundary.SharedVariableFamily

namespace SatBoundary.ResidualSubsumption

def Satisfies (a : Assignment) (f : CNF) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

def Entails (stronger weaker : CNF) : Prop :=
  ∀ a, Satisfies a stronger → Satisfies a weaker

theorem entails_of_clause_subsumption {stronger weaker : CNF}
    (covered : ∀ c ∈ weaker, ∃ d ∈ stronger, ∀ l ∈ d, l ∈ c) :
    Entails stronger weaker := by
  intro a ha c hc
  obtain ⟨d, hd, subset⟩ := covered c hc
  obtain ⟨l, hl, value⟩ := ha d hd
  exact ⟨l, subset l hl, value⟩

/-- In a disjunction of residuals, a weaker residual covers a stronger one. -/
theorem discard_entailed_branch {stronger weaker : CNF}
    (h : Entails stronger weaker) :
    (∃ a, Satisfies a stronger ∨ Satisfies a weaker) ↔
      (∃ a, Satisfies a weaker) := by
  constructor
  · rintro ⟨a, ha | ha⟩
    · exact ⟨a, h a ha⟩
    · exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Or.inr ha⟩

#print axioms entails_of_clause_subsumption
#print axioms discard_entailed_branch

end SatBoundary.ResidualSubsumption

namespace SatBoundary.ResidualSubsumption

/-- Residual after the x variables in the gated equality family are fixed.
    Here z is explicit and y encodes values of the remaining variables. -/
def accepts {m : Nat} (pattern y : Fin m → Bool) (z : Bool) : Prop :=
  ∀ i, y i = pattern i ∨ z = true

theorem patterns_eq_of_entails {m : Nat} {p q : Fin m → Bool}
    (h : ∀ y z, accepts p y z → accepts q y z) : p = q := by
  funext i
  have hp : accepts p p false := fun _ => Or.inl rfl
  rcases h p false hp i with hi | hi
  · exact hi
  · contradiction

#print axioms patterns_eq_of_entails

end SatBoundary.ResidualSubsumption

namespace SatBoundary.SharedCircuits

/-- A shared guard can be factored out of a group of residuals. -/
theorem factor_shared_guard {α : Type} (guard : Prop)
    (group : α → Prop) (witness : α) :
    (∃ i, guard ∨ group i) ↔ guard ∨ ∃ i, group i := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact Or.inl hi
    · exact Or.inr ⟨i, hi⟩
  · rintro (hg | ⟨i, hi⟩)
    · exact ⟨witness, Or.inl hg⟩
    · exact ⟨i, Or.inr hi⟩

/-- The disjunction of all 2^m connected residuals from the gated family
    is represented by the single Boolean constant true. -/
theorem gated_group_is_true {m : Nat} (y : Fin m → Bool) (z : Bool) :
    (∃ pattern : Fin m → Bool, ResidualSubsumption.accepts pattern y z) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨y, fun _ => Or.inl rfl⟩

/-- A variable split is existential quantification of that Boolean input. -/
theorem split_bool (f : Bool → Prop) :
    (∃ x, f x) ↔ (f false ∨ f true) := by
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hf | ht)
    · exact ⟨false, hf⟩
    · exact ⟨true, ht⟩

#print axioms factor_shared_guard
#print axioms gated_group_is_true
#print axioms split_bool

end SatBoundary.SharedCircuits

namespace SatBoundary.HiddenSelectors

/-- Projecting out a nonempty set of enabled selectors yields an OR of pairs. -/
theorem eliminate_selectors {m : Nat} (a b : Fin m → Bool) :
    (∃ s : Fin m → Bool, (∃ i, s i = true) ∧
      (∀ i, s i = true → a i = true ∧ b i = true)) ↔
      ∃ i, a i = true ∧ b i = true := by
  classical
  constructor
  · rintro ⟨s, ⟨i, hi⟩, hs⟩
    exact ⟨i, hs i hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun j => decide (j = i), ⟨i, by simp⟩, ?_⟩
    intro j hj
    have hji : j = i := of_decide_eq_true hj
    subst j
    exact hi

#print axioms eliminate_selectors

end SatBoundary.HiddenSelectors

namespace SatBoundary.HiddenSelectors

inductive Circuit where
  | zero
  | input (id : Nat)
  | andGate (left right : Circuit)
  | orGate (left right : Circuit)

def Circuit.eval (a : Nat → Bool) : Circuit → Bool
  | .zero => false
  | .input i => a i
  | .andGate l r => l.eval a && r.eval a
  | .orGate l r => l.eval a || r.eval a

def Circuit.gates : Circuit → Nat
  | .zero | .input _ => 0
  | .andGate l r | .orGate l r => 1 + l.gates + r.gates

def compilePairs : List (Nat × Nat) → Circuit
  | [] => .zero
  | (x, y) :: rest =>
    .orGate (.andGate (.input x) (.input y)) (compilePairs rest)

theorem compilePairs_correct (a : Nat → Bool) (ps : List (Nat × Nat)) :
    (compilePairs ps).eval a = true ↔
      ∃ p ∈ ps, a p.1 = true ∧ a p.2 = true := by
  induction ps with
  | nil => simp [compilePairs, Circuit.eval]
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    simp [compilePairs, Circuit.eval, ih]

theorem compilePairs_gates (ps : List (Nat × Nat)) :
    (compilePairs ps).gates = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    simp [compilePairs, Circuit.gates, ih]
    omega

#print axioms compilePairs_correct
#print axioms compilePairs_gates

end SatBoundary.HiddenSelectors

namespace SatBoundary.SharedCircuits

/-- Keep the independent subcircuit once and cofactor the entire dependent
    conjunction using the same value in every clause. -/
theorem factor_independent_constraint (independent : Bool)
    (dependent : Bool → Bool) :
    (∃ x, (independent && dependent x) = true) ↔
      (independent && (dependent false || dependent true)) = true := by
  rw [split_bool]
  cases independent <;> simp

/-- Independently eliminating a shared variable from the two constraints
    can turn a contradiction into a satisfiable result. -/
theorem shared_choice_is_necessary :
    (∃ x : Bool, x = true) ∧ (∃ x : Bool, (!x) = true) ∧
      ¬ (∃ x : Bool, x = true ∧ (!x) = true) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨x, hx, hn⟩
  subst x
  contradiction

#print axioms factor_independent_constraint
#print axioms shared_choice_is_necessary

end SatBoundary.SharedCircuits

namespace SatBoundary.SharedCircuits

/-- A single cached Boolean can serve both cofactors exactly when their
    outputs agree on the remaining inputs. -/
theorem one_value_for_both_iff (dependent : Bool → Bool) :
    (∃ cached, cached = dependent false ∧ cached = dependent true) ↔
      dependent false = dependent true := by
  constructor
  · rintro ⟨cached, hfalse, htrue⟩
    exact hfalse.symm.trans htrue
  · intro h
    exact ⟨dependent false, rfl, h⟩

theorem input_cannot_share_both_values :
    ¬ (∃ cached : Bool, cached = (fun x : Bool => x) false ∧
      cached = (fun x : Bool => x) true) := by
  intro h
  have eq := (one_value_for_both_iff (fun x : Bool => x)).mp h
  contradiction

#print axioms one_value_for_both_iff
#print axioms input_cannot_share_both_values

end SatBoundary.SharedCircuits

namespace SatBoundary.InputCache

def keys : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (keys n).map (false :: ·) ++ (keys n).map (true :: ·)

theorem keys_length (n : Nat) : (keys n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [keys, ih, Nat.pow_succ, Nat.mul_two]

theorem keys_nodup (n : Nat) : (keys n).Nodup := by
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    rw [keys, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (false :: ·) (by intro a b hab h; exact hab (List.cons.inj h).2) ih
    · exact List.Pairwise.map (true :: ·) (by intro a b hab h; exact hab (List.cons.inj h).2) ih
    · simp


#print axioms keys_length
#print axioms keys_nodup

end SatBoundary.InputCache

namespace SatBoundary.ResidualCache

/-- The clauses left by a pattern of x values in the gated equality
    example, with z at index 0 and consecutive y variables from start. -/
def residualKey (start : Nat) : List Bool → CNF
  | [] => []
  | b :: bs => [(start, b), (0, true)] :: residualKey (start+1) bs

theorem residualKey_injective (start : Nat) (a b : List Bool)
    (h : residualKey start a = residualKey start b) : a = b := by
  induction a generalizing start b with
  | nil => cases b <;> simp_all [residualKey]
  | cons x xs ih =>
    cases b with
    | nil => simp [residualKey] at h
    | cons y ys =>
      simp only [residualKey, List.cons.injEq, Prod.mk.injEq, true_and] at h
      rw [h.1.1, ih (start+1) ys h.2]

theorem distinct_residual_keys (m : Nat) :
    let rs := (InputCache.keys m).map (residualKey 1)
    rs.Nodup ∧ rs.length = 2^m := by
  constructor
  · exact List.Pairwise.map (residualKey 1)
      (fun a b hab h => hab (residualKey_injective 1 a b h))
      (InputCache.keys_nodup m)
  · simp [InputCache.keys_length]

#print axioms distinct_residual_keys

end SatBoundary.ResidualCache

namespace SatBoundary.AdaptiveOrdering

/-- Nodes carry arbitrary residual data. Child computation may inspect that
    data and choose a different unassigned variable in each branch. -/
def leaves {State : Type} (next : State → Bool → State) :
    Nat → State → Nat
  | 0, _ => 1
  | depth+1, state =>
    leaves next depth (next state false) + leaves next depth (next state true)

theorem full_expansion_leaves {State : Type} (next : State → Bool → State)
    (depth : Nat) (state : State) : leaves next depth state = 2^depth := by
  induction depth generalizing state with
  | zero => rfl
  | succ depth ih => simp [leaves, ih, Nat.pow_succ, Nat.mul_two]

/-- Adaptive choice preserves existence of a witness when the two children
    retain exactly the completions with the corresponding variable value. -/
theorem split_on_chosen_variable (solutions : Assignment → Prop)
    (chosen : Nat) :
    (∃ a, solutions a) ↔
      (∃ a, solutions a ∧ a chosen = false) ∨
      (∃ a, solutions a ∧ a chosen = true) := by
  constructor
  · rintro ⟨a, ha⟩
    cases h : a chosen
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩
  · rintro (⟨a, ha, _⟩ | ⟨a, ha, _⟩) <;> exact ⟨a, ha⟩

#print axioms full_expansion_leaves
#print axioms split_on_chosen_variable

end SatBoundary.AdaptiveOrdering

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

def Extends (mask : Nat → Bool) (partialValues full : Assignment) : Prop :=
  ∀ v, mask v = true → full v = partialValues v

/-- A derived conflict clause can exclude a partial assignment when
    every completion falsifies that clause. -/
theorem prune_by_learned_clause (f : CNF) (c : Clause)
    (mask : Nat → Bool) (partialValues : Assignment)
    (entailed : Entails f [c])
    (falsified : ∀ l ∈ c, mask l.1 = true ∧ partialValues l.1 ≠ l.2) :
    ¬ ∃ a, Satisfies a f ∧ Extends mask partialValues a := by
  rintro ⟨a, ha, hext⟩
  obtain ⟨l, hl, hval⟩ := entailed a ha c (by simp)
  obtain ⟨hm, hne⟩ := falsified l hl
  exact hne ((hext l.1 hm).symm.trans hval)

/-- Permanent learning only strengthens the constraints. An UNSAT result
    cached for the previous residual remains valid after adding clauses. -/
theorem cached_unsat_after_learning (residual learned : CNF)
    (cached : ¬ ∃ a, Satisfies a residual) :
    ¬ ∃ a, Satisfies a (residual ++ learned) := by
  rintro ⟨a, ha⟩
  apply cached
  exact ⟨a, fun c hc => ha c (List.mem_append_left learned hc)⟩

#print axioms prune_by_learned_clause
#print axioms cached_unsat_after_learning

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

def renameCNF (rename : Nat → Nat) (f : CNF) : CNF :=
  f.map (fun c => c.map (fun l => (rename l.1, l.2)))

theorem satisfies_rename_iff (rename : Nat → Nat) (a : Assignment) (f : CNF) :
    Satisfies a (renameCNF rename f) ↔ Satisfies (fun v => a (rename v)) f := by
  constructor
  · intro h c hc
    have hmem : c.map (fun l => (rename l.1, l.2)) ∈ renameCNF rename f :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨l, hl, hv⟩ := h _ hmem
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hl
    exact ⟨original, ho, hv⟩
  · intro h c hc
    unfold renameCNF at hc
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, hv⟩ := h original ho
    exact ⟨(rename l.1, l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, hv⟩

/-- Every clause of a renamed cached UNSAT formula may be covered by a
    stronger clause in the current residual. Then the current branch is UNSAT. -/
theorem prune_by_renamed_cache (cached current : CNF) (rename : Nat → Nat)
    (unsat : ¬ ∃ a, Satisfies a cached)
    (covered : ∀ c ∈ renameCNF rename cached,
      ∃ d ∈ current, ∀ l ∈ d, l ∈ c) :
    ¬ ∃ a, Satisfies a current := by
  rintro ⟨a, ha⟩
  have hr := entails_of_clause_subsumption covered a ha
  exact unsat ⟨fun v => a (rename v), (satisfies_rename_iff rename a cached).mp hr⟩

#print axioms satisfies_rename_iff
#print axioms prune_by_renamed_cache

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

/-- Enumerate the images of k source variables under all maps into targets.
    Repeated images are allowed. -/
def mapImages (targets : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => targets.flatMap (fun t => (mapImages targets k).map (t :: ·))

theorem mem_mapImages (targets : List Nat) (k : Nat) (images : List Nat) :
    images ∈ mapImages targets k ↔
      images.length = k ∧ ∀ x ∈ images, x ∈ targets := by
  induction k generalizing images with
  | zero => cases images <;> simp [mapImages]
  | succ k ih =>
    cases images <;> simp [mapImages, List.mem_flatMap, List.mem_map, ih, and_assoc, and_comm, and_left_comm]

private theorem length_flatMap_constant {α β : Type} (xs : List α)
    (f : α → List β) (size : Nat) (h : ∀ x, (f x).length = size) :
    (xs.flatMap f).length = xs.length * size := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h, ih, Nat.add_mul, Nat.add_comm]

theorem mapImages_length (targets : List Nat) (k : Nat) :
    (mapImages targets k).length = targets.length^k := by
  induction k with
  | zero => simp [mapImages]
  | succ k ih =>
    rw [mapImages, length_flatMap_constant _ _ (targets.length^k), Nat.pow_succ, Nat.mul_comm]
    intro t
    simp [ih]

#print axioms mem_mapImages
#print axioms mapImages_length

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

/-- Scan positive unit clauses and look up the corresponding negative unit.
    The variable in a matching pair gives the map from the cached template. -/
def unitCacheHit (current : CNF) : Bool :=
  current.any (fun c => match c with
    | [(v, true)] => current.contains [(v, false)]
    | _ => false)

theorem unitCacheHit_iff (current : CNF) :
    unitCacheHit current = true ↔
      ∃ v, [(v, true)] ∈ current ∧ [(v, false)] ∈ current := by
  unfold unitCacheHit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hit⟩
    cases c with
    | nil => simp at hit
    | cons l rest =>
      cases rest with
      | cons l' tail => simp at hit
      | nil =>
        rcases l with ⟨v, sign⟩
        cases sign
        · simp at hit
        · exact ⟨v, hc, by simpa using hit⟩
  · rintro ⟨v, hp, hn⟩
    exact ⟨[(v, true)], hp, by simpa using hn⟩

theorem unitCacheHit_unsat (current : CNF) (hit : unitCacheHit current = true) :
    ¬ ∃ a, Satisfies a current := by
  obtain ⟨v, hp, hn⟩ := (unitCacheHit_iff current).mp hit
  rintro ⟨a, ha⟩
  have ht : a v = true := by simpa using ha _ hp
  have hf : a v = false := by simpa using ha _ hn
  rw [ht] at hf
  contradiction

#print axioms unitCacheHit_iff
#print axioms unitCacheHit_unsat

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

def binaryConflict : CNF :=
  [[(0, true), (1, true)], [(0, true), (1, false)],
   [(0, false), (1, true)], [(0, false), (1, false)]]

example : unitCacheHit binaryConflict = false := by decide

theorem binaryConflict_unsat : ¬ ∃ a, Satisfies a binaryConflict := by
  rintro ⟨a, ha⟩
  cases h₀ : a 0 <;> cases h₁ : a 1
  · have h := ha [(0, true), (1, true)] (by simp [binaryConflict])
    simp [h₀, h₁] at h
  · have h := ha [(0, true), (1, false)] (by simp [binaryConflict])
    simp [h₀, h₁] at h
  · have h := ha [(0, false), (1, true)] (by simp [binaryConflict])
    simp [h₀, h₁] at h
  · have h := ha [(0, false), (1, false)] (by simp [binaryConflict])
    simp [h₀, h₁] at h

#print axioms binaryConflict_unsat

end SatBoundary.ConflictCaching

namespace SatBoundary.ImplicationCache

open ResidualSubsumption

def flip (l : Literal) : Literal := (l.1, !l.2)

inductive Path (f : CNF) : Literal → Literal → Prop
  | refl (l) : Path f l l
  | step {u v w} (edge : [flip u, v] ∈ f) (rest : Path f v w) : Path f u w

theorem path_sound {f : CNF} {u v : Literal} (p : Path f u v)
    (a : Assignment) (sat : Satisfies a f) :
    a u.1 = u.2 → a v.1 = v.2 := by
  induction p with
  | refl => exact id
  | @step u v w edge rest ih =>
    intro hu
    apply ih
    obtain ⟨l, hl, h⟩ := sat _ edge
    simp at hl
    rcases hl with rfl | rfl
    · cases u with
      | mk n sign => cases sign <;> simp_all [flip]
    · exact h

theorem cycle_unsat {f : CNF} (n : Nat)
    (forward : Path f (n, true) (n, false))
    (backward : Path f (n, false) (n, true)) :
    ¬ ∃ a, Satisfies a f := by
  rintro ⟨a, ha⟩
  cases h : a n
  · have bad := path_sound backward a ha h
    simp [h] at bad
  · have bad := path_sound forward a ha h
    simp [h] at bad

theorem padded_binary_conflict_unsat :
    ¬ ∃ a, Satisfies a
      (ConflictCaching.binaryConflict.flatMap
        (fun c => [c ++ [(2, true)], c ++ [(2, false)]])) := by
  rintro ⟨a, ha⟩
  apply ConflictCaching.binaryConflict_unsat
  refine ⟨a, ?_⟩
  intro c hc
  have padded : c ++ [(2, !a 2)] ∈
      ConflictCaching.binaryConflict.flatMap
        (fun c => [c ++ [(2, true)], c ++ [(2, false)]]) := by
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    cases a 2 <;> simp
  obtain ⟨l, hl, hv⟩ := ha _ padded
  simp only [List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact ⟨l, hl, hv⟩
  · change a 2 = !(a 2) at hv
    cases h : a 2 <;> simp [h] at hv

#print axioms cycle_unsat
#print axioms padded_binary_conflict_unsat

end SatBoundary.ImplicationCache

namespace SatBoundary.ImplicationCache

open ResidualSubsumption

/-- Resolving the two opposite extensions of a clause recovers that clause.
    When the common clause is binary, it can be added to the implication graph. -/
theorem learn_common_clause {f : CNF} (c : Clause) (z : Nat)
    (positive : c ++ [(z, true)] ∈ f)
    (negative : c ++ [(z, false)] ∈ f) :
    Entails f [c] := by
  intro a ha d hd
  have eq : d = c := by simpa using hd
  subst d
  have pick : c ++ [(z, !a z)] ∈ f := by
    cases h : a z
    · simpa [h] using positive
    · simpa [h] using negative
  obtain ⟨l, hl, hv⟩ := ha _ pick
  simp only [List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact ⟨l, hl, hv⟩
  · change a z = !(a z) at hv
    cases h : a z <;> simp [h] at hv

#print axioms learn_common_clause

end SatBoundary.ImplicationCache

namespace SatBoundary.ImplicationCache

open ResidualSubsumption

/-- Resolution is sound with no bound on the widths of the parent clauses. -/
theorem learn_resolvent {f : CNF} (left right : Clause) (z : Nat)
    (positive : left ++ [(z, true)] ∈ f)
    (negative : right ++ [(z, false)] ∈ f) :
    Entails f [left ++ right] := by
  intro a ha c hc
  have eq : c = left ++ right := by simpa using hc
  subst c
  cases hz : a z
  · obtain ⟨l, hl, hv⟩ := ha _ positive
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact ⟨l, List.mem_append_left right hl, hv⟩
    · simp [hz] at hv
  · obtain ⟨l, hl, hv⟩ := ha _ negative
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact ⟨l, List.mem_append_right left hl, hv⟩
    · simp [hz] at hv

/-- A normalized clause can be encoded by one ternary digit per variable:
    absent, positive, or negative. This count includes the empty clause. -/
theorem normalized_clause_codes (n : Nat) :
    (ConflictCaching.mapImages [0, 1, 2] n).length = 3^n := by
  rw [ConflictCaching.mapImages_length]
  rfl

#print axioms learn_resolvent
#print axioms normalized_clause_codes

end SatBoundary.ImplicationCache

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

def SameModels (first second : CNF) : Prop :=
  ∀ a, Satisfies a first ↔ Satisfies a second

theorem learn_preserves_models (residual learned : CNF)
    (sound : Entails residual learned) :
    SameModels (residual ++ learned) residual := by
  intro a
  constructor
  · intro h c hc
    exact h c (List.mem_append_left learned hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · exact sound a h c hc

/-- Equivalent cache entries can share their decision even if they learned
    different sound clauses. Each learned clause must follow from its own residual. -/
theorem same_models_after_learning (r s l rLearned : CNF)
    (equivalent : SameModels r s)
    (leftSound : Entails r l) (rightSound : Entails s rLearned) :
    SameModels (r ++ l) (s ++ rLearned) := by
  intro a
  exact (learn_preserves_models r l leftSound a).trans
    ((equivalent a).trans (learn_preserves_models s rLearned rightSound a).symm)

#print axioms same_models_after_learning

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

/-- Comparing against the CNF consisting of one empty clause decides UNSAT. -/
theorem sameModels_false_iff_unsat (f : CNF) :
    SameModels f [[]] ↔ ¬ ∃ a, Satisfies a f := by
  have noModel (a : Assignment) : ¬ Satisfies a [[]] := by
    intro h
    obtain ⟨l, hl, _⟩ := h [] (by simp)
    simp at hl
  constructor
  · rintro h ⟨a, ha⟩
    exact noModel a ((h a).mp ha)
  · intro h a
    exact ⟨fun ha => False.elim (h ⟨a, ha⟩),
      fun ha => False.elim (noModel a ha)⟩

#print axioms sameModels_false_iff_unsat

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

def subsumesCNF (strong weak : CNF) : Bool :=
  weak.all (fun c => strong.any (fun d => d.all (fun l => c.contains l)))

theorem subsumesCNF_sound {strong weak : CNF} (h : subsumesCNF strong weak = true) :
    Entails strong weak := by
  apply entails_of_clause_subsumption
  intro c hc
  have hcover := List.all_eq_true.mp h c hc
  obtain ⟨d, hd, hsub⟩ := List.any_eq_true.mp hcover
  exact ⟨d, hd, fun l hl => by simpa using List.all_eq_true.mp hsub l hl⟩

theorem mutual_subsumption_sound {a b : CNF}
    (ab : subsumesCNF a b = true) (ba : subsumesCNF b a = true) :
    SameModels a b :=
  fun x => ⟨subsumesCNF_sound ab x, subsumesCNF_sound ba x⟩

def forcedUnit : CNF := [[(0, true)]]
def hiddenUnit : CNF := [[(0, true), (1, true)], [(0, true), (1, false)]]

theorem hiddenUnit_same_models : SameModels hiddenUnit forcedUnit := by
  intro a
  constructor
  · exact ImplicationCache.learn_common_clause [(0, true)] 1 (by decide) (by decide) a
  · exact subsumesCNF_sound (show subsumesCNF forcedUnit hiddenUnit = true by decide) a

example : subsumesCNF hiddenUnit forcedUnit = false := by decide

#print axioms mutual_subsumption_sound
#print axioms hiddenUnit_same_models

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

/-- A merge found after sound learning also applies to the original residuals. -/
theorem merge_via_learned_subsumption (a b la lb : CNF)
    (ha : Entails a la) (hb : Entails b lb)
    (ab : subsumesCNF (a ++ la) (b ++ lb) = true)
    (ba : subsumesCNF (b ++ lb) (a ++ la) = true) :
    SameModels a b := by
  intro x
  exact (learn_preserves_models a la ha x).symm.trans
    ((mutual_subsumption_sound ab ba x).trans (learn_preserves_models b lb hb x))

theorem hiddenUnit_merge_after_learning : SameModels hiddenUnit forcedUnit := by
  apply merge_via_learned_subsumption hiddenUnit forcedUnit forcedUnit []
  · exact ImplicationCache.learn_common_clause [(0, true)] 1 (by decide) (by decide)
  · intro a ha c hc
    simp at hc
  · decide
  · decide

#print axioms merge_via_learned_subsumption
#print axioms hiddenUnit_merge_after_learning

end SatBoundary.ConflictCaching

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

/-- Learning only positive subclauses cannot shorten a bare long disjunction.
    A variable omitted from the proposed clause witnesses the failed entailment. -/
theorem positive_clause_cannot_drop_variable (original proposed : List Nat)
    (v : Nat) (present : v ∈ original) (omitted : v ∉ proposed) :
    ¬ Entails [original.map (fun u => (u, true))]
      [proposed.map (fun u => (u, true))] := by
  intro entail
  let a : Assignment := fun u => u == v
  have hsat : Satisfies a [original.map (fun u => (u, true))] := by
    intro c hc
    have eq : c = original.map (fun u => (u, true)) := by simpa using hc
    subst c
    exact ⟨(v, true), List.mem_map.mpr ⟨v, present, rfl⟩, by simp [a]⟩
  obtain ⟨l, hl, hv⟩ := entail a hsat (proposed.map (fun u => (u, true))) (by simp)
  change l ∈ proposed.map (fun u => (u, true)) at hl
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
  have eq : u = v := by simpa [a] using hv
  exact omitted (eq ▸ hu)

/-- Distinct insertions and first visits have additive budgets. This counts
    progress events, so repeated failed probes need a separate cost argument. -/
theorem distinct_progress_budget (learned misses clauseCap classCap : Nat)
    (hLearned : learned ≤ clauseCap) (hMisses : misses ≤ classCap) :
    learned + misses ≤ clauseCap + classCap :=
  Nat.add_le_add hLearned hMisses

#print axioms positive_clause_cannot_drop_variable
#print axioms distinct_progress_budget

end SatBoundary.ConflictCaching

namespace SatBoundary.InputCache

theorem mem_keys_iff (m : Nat) (bits : List Bool) :
    bits ∈ keys m ↔ bits.length = m := by
  induction m generalizing bits with
  | zero => cases bits <;> simp [keys]
  | succ m ih =>
    cases bits with
    | nil => simp [keys, List.mem_map]
    | cons bit rest =>
      cases bit <;> simp [keys, List.mem_map, ih]

/-- A collision-free, fixed-length key for every branch pattern needs at
    least one bit per branched variable. -/
theorem fixed_key_width_lower_bound (m k : Nat) (encode : List Bool → List Bool)
    (width : ∀ bits ∈ keys m, (encode bits).length = k)
    (separate : ∀ a ∈ keys m, ∀ b ∈ keys m, encode a = encode b → a = b) :
    m ≤ k := by
  have hd : ((keys m).map encode).Nodup := by
    apply (List.pairwise_map).2
    apply (List.pairwise_iff_getElem).2
    intro i j hi hj hij eq
    have hm := List.getElem_mem (l := keys m) (n := i) hi
    have hn := List.getElem_mem (l := keys m) (n := j) hj
    have hab := separate _ hm _ hn eq
    exact (Nat.ne_of_lt hij) ((List.getElem_inj (h₀ := hi) (h₁ := hj) (keys_nodup m)).mp hab)
  have hsub : (keys m).map encode ⊆ keys k := by
    intro bits hb
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hb
    exact (mem_keys_iff k _).mpr (width source hs)
  have hcount := hd.length_le_of_subset hsub
  simp only [List.length_map, keys_length] at hcount
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcount

#print axioms fixed_key_width_lower_bound

end SatBoundary.InputCache

namespace SatBoundary.AdaptiveOrdering

/-- If every distinct pair occurs together in a clause, every assigned
    variable remains on the boundary whenever some variable is unassigned. -/
theorem dense_boundary (f : CNF) (assigned : Nat → Bool)
    (pairClause : ∀ u v : Nat, u ≠ v →
      ∃ c ∈ f, (u, true) ∈ c ∧ (v, true) ∈ c)
    (remaining : ∃ v, assigned v = false) (u : Nat)
    (hu : assigned u = true) : boundary f assigned u := by
  obtain ⟨v, hv⟩ := remaining
  have different : u ≠ v := by
    intro h
    subst v
    rw [hu] at hv
    contradiction
  obtain ⟨c, hc, huc, hvc⟩ := pairClause u v different
  exact ⟨hu, c, hc, ⟨(u, true), huc, rfl⟩, ⟨(v, true), hvc, hv⟩⟩

#print axioms dense_boundary

end SatBoundary.AdaptiveOrdering

namespace SatBoundary.AdaptiveOrdering

open ResidualSubsumption

/-- A variable that occurs only with one polarity can be set to satisfy
    that polarity without losing an existing satisfying assignment. -/
theorem set_pure_literal (f : CNF) (v : Nat) (polarity : Bool)
    (pure : ∀ c ∈ f, ∀ l ∈ c, l.1 = v → l.2 = polarity) :
    (∃ a, Satisfies a f) ↔ (∃ a, Satisfies a f ∧ a v = polarity) := by
  constructor
  · rintro ⟨a, ha⟩
    let b : Assignment := fun u => if u = v then polarity else a u
    refine ⟨b, ?_, by simp [b]⟩
    intro c hc
    obtain ⟨l, hl, hv⟩ := ha c hc
    refine ⟨l, hl, ?_⟩
    by_cases eq : l.1 = v
    · simpa [b, eq] using (pure c hc l hl eq).symm
    · simpa [b, eq] using hv
  · rintro ⟨a, h, _⟩
    exact ⟨a, h⟩

#print axioms set_pure_literal

end SatBoundary.AdaptiveOrdering

namespace SatBoundary.ImplicationCache

open ResidualSubsumption

def paddedConflict : CNF :=
  ConflictCaching.binaryConflict.flatMap
    (fun c => [c ++ [(2, true)], c ++ [(2, false)]])

example : ∀ v : Fin 3, ∀ polarity : Bool,
    paddedConflict.any (fun c => c.contains (v.val, polarity)) = true := by decide

example : paddedConflict.all (fun c => c.length == 3) = true := by decide

/-- Four resolution steps recover the binary conflict from eight ternary clauses. -/
theorem learn_binary_conflict_from_padded :
    Entails paddedConflict ConflictCaching.binaryConflict := by
  intro a ha c hc
  have extension (sign : Bool) : c ++ [(2, sign)] ∈ paddedConflict := by
    apply List.mem_flatMap.mpr
    exact ⟨c, hc, by cases sign <;> simp⟩
  exact learn_common_clause c 2 (extension true) (extension false) a ha c (by simp)

#print axioms learn_binary_conflict_from_padded

end SatBoundary.ImplicationCache

namespace SatBoundary.ImplicationCache

open ResidualSubsumption

/-- An arbitrarily long hidden implication chain. Each link is represented
    by two ternary clauses, with opposite signs on a shared guard. -/
def hiddenChain (length guard : Nat) : CNF :=
  [[(0, true)], [(length, false)]] ++
    (List.range length).flatMap (fun i =>
      [[(i, false), (i+1, true), (guard, true)],
       [(i, false), (i+1, true), (guard, false)]])

theorem hiddenChain_unsat (length guard : Nat) :
    ¬ ∃ a, Satisfies a (hiddenChain length guard) := by
  rintro ⟨a, ha⟩
  have start : a 0 = true := by simpa using ha [(0, true)] (by simp [hiddenChain])
  have lastFalse : a length = false := by
    simpa using ha [(length, false)] (by simp [hiddenChain])
  have link (i : Nat) (hi : i < length) : a i = true → a (i+1) = true := by
    intro ht
    have pos : [(i, false), (i+1, true)] ++ [(guard, true)] ∈ hiddenChain length guard := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
    have neg : [(i, false), (i+1, true)] ++ [(guard, false)] ∈ hiddenChain length guard := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
    have hc := learn_common_clause [(i, false), (i+1, true)] guard pos neg a ha
    simpa [ht] using hc [(i, false), (i+1, true)] (by simp)
  have reaches (i : Nat) (hi : i ≤ length) : a i = true := by
    induction i with
    | zero => exact start
    | succ i ih => exact link i (by omega) (ih (by omega))
  have lastTrue := reaches length (Nat.le_refl _)
  rw [lastTrue] at lastFalse
  contradiction

#print axioms hiddenChain_unsat

end SatBoundary.ImplicationCache

namespace SatBoundary.ImplicationCache

open ResidualSubsumption

/-- Verify a found conflict path without trusting the order used to learn it. -/
theorem learned_path_conflict {f learned : CNF} {source sink : Nat}
    (sound : Entails f learned)
    (start : [(source, true)] ∈ f) (stop : [(sink, false)] ∈ f)
    (path : Path learned (source, true) (sink, true)) :
    ¬ ∃ a, Satisfies a f := by
  rintro ⟨a, ha⟩
  have hs : a source = true := by simpa using ha _ start
  have ht : a sink = false := by simpa using ha _ stop
  have reached := path_sound path a (sound a ha) hs
  change a sink = true at reached
  rw [ht] at reached
  contradiction

#print axioms learned_path_conflict

end SatBoundary.ImplicationCache

namespace SatBoundary.ImplicationCache

/-- Equal features force equal scores for any deterministic static ranker,
    including a neural network and a degree heuristic. -/
theorem matched_feature_scores {Edge Feature Score : Type}
    (features : Edge → Feature) (rank : Feature → Score) {real decoy : Edge}
    (matched : features real = features decoy) :
    rank (features real) = rank (features decoy) :=
  congrArg rank matched

#print axioms matched_feature_scores

end SatBoundary.ImplicationCache

namespace SatBoundary.TaskBound

private theorem mem_keys_of_length (key : List Bool) :
    key ∈ InputCache.keys key.length := by
  induction key with
  | nil => simp [InputCache.keys]
  | cons bit tail ih =>
    cases bit <;> simp [InputCache.keys, ih]

/-- A surviving representative is uniquely determined, up to its residual, by its
    values on a list covering the boundary. The list can include additional variables. -/
theorem frontier_length_le (f : CNF) (assigned : Nat → Bool)
    (boundaryVars : List Nat) (parents : List Assignment)
    (covers : ∀ v, boundary f assigned v → v ∈ boundaryVars)
    (live : ∀ a ∈ parents, survives f assigned a)
    (distinct : (parents.map (residual f assigned)).Nodup) :
    parents.length ≤ 2 ^ boundaryVars.length := by
  let key (a : Assignment) := boundaryVars.map a
  have keyDistinct : (parents.map key).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp distinct)
    intro a c ha hc different same
    have agree : ∀ v, boundary f assigned v → a v = c v := by
      intro v hv
      exact List.map_inj_left.mp same v (covers v hv)
    have equal := residual_eq_of_agree_on_boundary f assigned a c
      (live a ha) (live c hc) agree
    exact different equal
  have subset : parents.map key ⊆ InputCache.keys boundaryVars.length := by
    intro bits hbits
    rcases List.mem_map.mp hbits with ⟨a, _, rfl⟩
    simpa [key] using mem_keys_of_length (key a)
  simpa [InputCache.keys_length] using keyDistinct.length_le_of_subset subset

/-- The two children generated from every retained representative, before pruning. -/
def children (v : Nat) (parents : List Assignment) : List Assignment :=
  parents.flatMap fun a =>
    [fun x => if x = v then false else a x, fun x => if x = v then true else a x]

private theorem children_length (v : Nat) (parents : List Assignment) :
    (children v parents).length = 2 * parents.length := by
  induction parents with
  | nil => simp [children]
  | cons a rest ih =>
    simp only [children, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem sum_le_length_mul (xs : List Nat) (cap : Nat)
    (bounded : ∀ x ∈ xs, x ≤ cap) : xs.sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head := bounded x (by simp)
    have tail := ih (fun y hy => bounded y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Count the root and every generated child in a fixed variable order.
    At each cut the retained assignments must survive and have pairwise distinct
    residuals. The theorem allows early pruning, represented by empty frontiers. -/
theorem fixed_order_task_bound (f : CNF) (order : List Nat) (b : Nat)
    (parents : Fin order.length → List Assignment)
    (boundaryVars : Fin order.length → List Nat)
    (covers : ∀ i v, boundary f (fun x => (order.take i.val).contains x) v →
      v ∈ boundaryVars i)
    (width : ∀ i, (boundaryVars i).length ≤ b)
    (live : ∀ i a, a ∈ parents i →
      survives f (fun x => (order.take i.val).contains x) a)
    (distinct : ∀ i,
      ((parents i).map (residual f (fun x => (order.take i.val).contains x))).Nodup) :
    1 + (List.ofFn fun i => (children order[i] (parents i)).length).sum ≤
      1 + 2 * order.length * 2 ^ b := by
  let counts := List.ofFn fun i => (children order[i] (parents i)).length
  have bound := sum_le_length_mul counts (2 * 2 ^ b) (by
    intro count hcount
    rcases List.mem_ofFn.mp hcount with ⟨i, rfl⟩
    rw [children_length]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (frontier_length_le f _ (boundaryVars i) (parents i)
      (covers i) (live i) (distinct i)) (Nat.pow_le_pow_right (by decide) (width i)))
  have size : counts.length = order.length := List.length_ofFn
  rw [size] at bound
  simpa only [counts, ← Nat.mul_assoc, Nat.mul_comm order.length 2] using
    Nat.add_le_add_left bound 1

#print axioms fixed_order_task_bound

end SatBoundary.TaskBound

namespace SatBoundary.SharedVariableExample

/-- Immediate duplicate detection misses the merge after the matching pair. -/
theorem delayed_merge :
    residual formula (assignedThrough 1) (values false false false) ≠
      residual formula (assignedThrough 1) (values false true false) := by
  rw [x_false, x_true]
  decide

#print axioms delayed_merge

end SatBoundary.SharedVariableExample

namespace SatBoundary.AdaptiveOrdering

/-- Two surviving equality-block branches remain semantically different
    while at least one variable in the block is still unassigned. -/
theorem equality_block_delays_merge {α : Type} (remaining : α → Prop)
    (witness : ∃ i, remaining i) :
    ¬ ∀ a : α → Bool,
      (∀ i, remaining i → a i = false) ↔ (∀ i, remaining i → a i = true) := by
  intro same
  obtain ⟨i, hi⟩ := witness
  have impossible := ((same (fun _ => false)).mp (fun _ _ => rfl)) i hi
  contradiction

/-- Once all block variables are assigned, both matching paths leave the
    same condition on the rest of the input. -/
theorem equality_block_merges_at_end {α : Type} (remaining : α → Prop)
    (empty : ∀ i, ¬ remaining i) (a : α → Bool) (rest : Prop) :
    ((∀ i, remaining i → a i = false) ∧ rest) ↔
      ((∀ i, remaining i → a i = true) ∧ rest) := by
  exact ⟨fun h => ⟨fun i hi => False.elim (empty i hi), h.2⟩,
    fun h => ⟨fun i hi => False.elim (empty i hi), h.2⟩⟩

#print axioms equality_block_delays_merge
#print axioms equality_block_merges_at_end

end SatBoundary.AdaptiveOrdering

namespace SatBoundary.AdaptiveOrdering

/-- One assignment leaves either partner value possible in an XOR constraint. -/
theorem xor_one_choice_stalls (x y : Bool) :
    ∃ z, (x != y) = z := ⟨x != y, rfl⟩

/-- Complementing both chosen inputs leaves the forced output unchanged. -/
theorem xor_two_choices_merge (x y : Bool) :
    ((!x) != (!y)) = (x != y) := by
  cases x <;> cases y <;> decide

#print axioms xor_one_choice_stalls
#print axioms xor_two_choices_merge

end SatBoundary.AdaptiveOrdering
