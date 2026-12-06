import SatResolutionRestriction

/-! The lower bound allows bounded-premise semantic clause inference.
The axioms may also include any clauses satisfied by all critical matchings. -/

namespace SatResolutionStrong

open SatResolutionCache (Literal Clause CNF)
open SatResolutionCritical (Critical ClauseTrue literalTrue expand expand_correct)
open SatResolutionPigeonhole (pigeons holes formula pairs var)
open SatResolutionRestriction (DagWith BaseGood Refutation discardBlock expandWellFormed initialBaseGood)

/-- Clause inference may use semantic entailment on critical matchings.
    Sound inference on all Boolean assignments is a special case. -/
def CriticalEntails (n : Nat) (parents : CNF) (c : Clause) : Prop :=
  ∀ i place, Critical n i place →
    (∀ p ∈ parents, ClauseTrue n place p) → ClauseTrue n place c

/-- Reverse topological order, with reusable premises and an explicit fan-in limit. -/
inductive ClauseDagWith (arity n : Nat) (base : CNF) : CNF → Prop
  | nil : ClauseDagWith arity n base []
  | add {prior parents : CNF} {c : Clause} :
      ClauseDagWith arity n base prior → parents ⊆ prior ++ base → parents.length ≤ arity →
      CriticalEntails n parents c → ClauseDagWith arity n base (c :: prior)

abbrev ClauseDag := ClauseDagWith 3

def BooleanClauseTrue (assignment : Nat → Bool) (c : Clause) : Prop :=
  ∃ l : Literal, l ∈ c ∧ assignment l.1 = l.2

def BooleanEntails (parents : CNF) (c : Clause) : Prop :=
  ∀ assignment : Nat → Bool,
    (∀ p ∈ parents, BooleanClauseTrue assignment p) → BooleanClauseTrue assignment c

theorem criticalOfBoolean {n : Nat} {parents : CNF} {c : Clause}
    (sound : BooleanEntails parents c) : CriticalEntails n parents c := by
  intro i place critical all
  let assignment (v : Nat) : Bool := decide (v / n ≤ n ∧ place (v / n) = v % n)
  have agree (d : Clause) : BooleanClauseTrue assignment d ↔ ClauseTrue n place d := by
    have literal (l : Literal) : assignment l.1 = l.2 ↔ literalTrue n place l := by
      rcases l with ⟨v, b⟩
      cases b <;> simp [assignment, literalTrue]
    constructor
    · rintro ⟨l, hl, hv⟩
      exact ⟨l, hl, (literal l).mp hv⟩
    · rintro ⟨l, hl, hv⟩
      exact ⟨l, hl, (literal l).mpr hv⟩
  exact (agree c).mp (sound assignment (fun p hp => (agree p).mpr (all p hp)))

theorem ClauseDagWith.addBoolean {arity n : Nat} {base prior parents : CNF} {c : Clause}
    (proof : ClauseDagWith arity n base prior) (available : parents ⊆ prior ++ base)
    (within : parents.length ≤ arity) (inference : BooleanEntails parents c) :
    ClauseDagWith arity n base (c :: prior) :=
  .add proof available within (criticalOfBoolean inference)

theorem expandDag {arity n : Nat} (positive : 0 < n) {base lines : CNF}
    (proof : ClauseDagWith arity n base lines) :
    DagWith arity n (base.map fun c => some (expand n c)) (lines.map fun c => some (expand n c)) := by
  induction proof with
  | nil => exact .nil
  | @add prior parents c _ available arity inference ih =>
      refine .addMany (parents := parents.map (fun d => some (expand n d))) ih ?_
        (by simpa using arity) ?_
      · intro d hd
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        rw [← List.map_append]
        exact List.mem_map.mpr ⟨p, available hp, rfl⟩
      · intro i place critical all
        apply (expand_correct positive critical _).mpr
        apply inference i place critical
        intro p hp
        exact (expand_correct positive critical p).mp
          (all _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- Extra axioms may encode any condition satisfied by every critical matching. -/
def CriticalAxioms (n : Nat) (extras : CNF) : Prop :=
  ∀ c ∈ extras, ∀ i place, Critical n i place → ClauseTrue n place c

theorem baseWithExtras {n : Nat} (positive : 0 < n) {extras : CNF}
    (allowed : CriticalAxioms n extras) :
    BaseGood n (((formula n) ++ extras).map fun c => some (expand n c)) := by
  intro c hc i j left right
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hd with original | added
  · exact initialBaseGood positive _ (List.mem_map.mpr ⟨d, original, rfl⟩) i j left right
  · obtain ⟨place, critical, rejects⟩ := left
    exact False.elim (rejects ((expand_correct positive critical d).mpr
      (allowed d added i place critical)))

/-- The same exponential bound holds with bounded-premise semantic inferences
    and arbitrary critical-valid clausal axioms. -/
theorem strongerExponentialWith {arity n m : Nat} (pos : 0 < m)
    (enough : 2 * discardBlock arity * m ≤ n)
    {extras lines : CNF} (allowed : CriticalAxioms n extras)
    (proof : ClauseDagWith arity n (formula n ++ extras) lines)
    (empty : [] ∈ lines ++ (formula n ++ extras)) : 2 ^ m ≤ lines.length := by
  have scale : 0 < 2 * discardBlock arity * m :=
    Nat.mul_pos (Nat.mul_pos (by decide) (SatResolutionRestriction.discardBlockPositive arity)) pos
  have positive : 0 < n := Nat.lt_of_lt_of_le scale enough
  let refutation : Refutation n arity := {
    base := (formula n ++ extras).map fun c => some (expand n c)
    lines := lines.map fun c => some (expand n c)
    dag := expandDag positive proof
    wf := by
      intro c hc
      rw [← List.map_append] at hc
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
      exact expandWellFormed n positive d
    good := baseWithExtras positive allowed
    empty := by
      rw [← List.map_append]
      exact List.mem_map.mpr ⟨[], empty, rfl⟩ }
  simpa [refutation] using SatResolutionRestriction.refutationExponentialWith pos enough refutation

theorem strongerExponential {n m : Nat} (pos : 0 < m) (enough : 144 * m ≤ n)
    {extras lines : CNF} (allowed : CriticalAxioms n extras)
    (proof : ClauseDag n (formula n ++ extras) lines)
    (empty : [] ∈ lines ++ (formula n ++ extras)) : 2 ^ m ≤ lines.length :=
  strongerExponentialWith pos enough allowed proof empty

/-- Functionality forbids each pigeon from using two distinct holes. -/
def functionality (n : Nat) : CNF :=
  (pigeons n).flatMap fun p => (pairs (holes n)).map fun (h, k) =>
    [(var n p h, false), (var n p k, false)]

/-- Onto clauses require every hole to be occupied. -/
def onto (n : Nat) : CNF :=
  (holes n).map fun h => (pigeons n).map fun p => (var n p h, true)

private theorem distinctPair {xs : List Nat} {h k : Nat} (unique : xs.Nodup)
    (mem : (h, k) ∈ pairs xs) : h ∈ xs ∧ k ∈ xs ∧ h ≠ k := by
  induction xs with
  | nil => simp [pairs] at mem
  | cons a tail ih =>
      obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
      rcases List.mem_append.mp mem with head | late
      · obtain ⟨x, hx, eq⟩ := List.mem_map.mp head
        cases eq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hx, fun h => fresh (h ▸ hx)⟩
      · obtain ⟨hh, hk, ne⟩ := ih tailUnique late
        exact ⟨List.mem_cons_of_mem _ hh, List.mem_cons_of_mem _ hk, ne⟩

theorem functionalityValid (n : Nat) : CriticalAxioms n (functionality n) := by
  intro c hc i place critical
  obtain ⟨p, hp, inner⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨h, k⟩, member, rfl⟩ := List.mem_map.mp inner
  have ⟨hh, hk, distinct⟩ := distinctPair List.nodup_range member
  have ⟨hDiv, hMod⟩ := SatResolutionCritical.divModVar (p := p) (List.mem_range.mp hh)
  have ⟨kDiv, kMod⟩ := SatResolutionCritical.divModVar (p := p) (List.mem_range.mp hk)
  by_cases occupied : place p = h
  · refine ⟨(var n p k, false), by simp, ?_⟩
    simp only [literalTrue, kDiv, kMod, Bool.false_eq_true, iff_false]
    exact fun other => distinct (occupied.symm.trans other.2)
  · exact ⟨(var n p h, false), by simp, by simp [literalTrue, hDiv, hMod, occupied]⟩

theorem ontoValid (n : Nat) : CriticalAxioms n (onto n) := by
  intro c hc i place critical
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
  have inside : h < n := List.mem_range.mp hh
  obtain ⟨p, hp, _, atHole⟩ := critical.onto h inside
  have ⟨quot, rem⟩ := SatResolutionCritical.divModVar (p := p) inside
  exact ⟨(var n p h, true), List.mem_map.mpr
    ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp), rfl⟩,
    by simp [literalTrue, quot, rem, hp, atHole]⟩

theorem functionalOntoExponentialWith {arity n m : Nat} (pos : 0 < m)
    (enough : 2 * discardBlock arity * m ≤ n)
    {lines : CNF} (proof : ClauseDagWith arity n (formula n ++ (functionality n ++ onto n)) lines)
    (empty : [] ∈ lines ++ (formula n ++ (functionality n ++ onto n))) :
    2 ^ m ≤ lines.length := by
  apply strongerExponentialWith pos enough _ proof empty
  intro c hc
  exact (List.mem_append.mp hc).elim (fun h => functionalityValid n c h) (fun h => ontoValid n c h)

theorem functionalOntoExponential {n m : Nat} (pos : 0 < m) (enough : 144 * m ≤ n)
    {lines : CNF} (proof : ClauseDag n (formula n ++ (functionality n ++ onto n)) lines)
    (empty : [] ∈ lines ++ (formula n ++ (functionality n ++ onto n))) :
    2 ^ m ≤ lines.length := by
  apply strongerExponential pos enough _ proof empty
  intro c hc
  exact (List.mem_append.mp hc).elim (fun h => functionalityValid n c h) (fun h => ontoValid n c h)

/-- There is also a growing-fan-in family: with k parents allowed, a
    cubic number of holes still forces at least 2^k inference lines. -/
def holesForFanIn (k : Nat) : Nat := 2 * discardBlock k * k

theorem holesForFanIn_cubic (k : Nat) : holesForFanIn k ≤ 12 * (k + 1) ^ 3 := by
  have first : 2 * (k + 1) + 1 ≤ 3 * (k + 1) := by omega
  have bound : discardBlock k ≤ (3 * (k + 1)) * (2 * (k + 1)) :=
    Nat.mul_le_mul_right _ first
  calc
    _ ≤ 2 * ((3 * (k + 1)) * (2 * (k + 1))) * (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 bound) (by omega)
    _ = _ := by simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem growingFanInExponential {k : Nat} (positive : 0 < k) {lines : CNF}
    (proof : ClauseDagWith k (holesForFanIn k)
      (formula (holesForFanIn k) ++ (functionality (holesForFanIn k) ++ onto (holesForFanIn k))) lines)
    (empty : [] ∈ lines ++
      (formula (holesForFanIn k) ++ (functionality (holesForFanIn k) ++ onto (holesForFanIn k)))) :
    2 ^ k ≤ lines.length :=
  functionalOntoExponentialWith positive (Nat.le_refl _) proof empty

/-- If a semantic rule may cite the entire input in one inference, line count
    alone has no lower bound beyond one line on this family. -/
theorem unboundedFanInOneLine (n : Nat) :
    ClauseDagWith (formula n).length n (formula n) [[]] := by
  refine .add (parents := formula n) .nil (fun _ h => h) (Nat.le_refl _) ?_
  apply criticalOfBoolean
  intro assignment premises
  exact False.elim (SatResolutionPigeonhole.unsatisfiable n assignment premises)

#print axioms criticalOfBoolean
#print axioms strongerExponentialWith
#print axioms strongerExponential
#print axioms functionalOntoExponentialWith
#print axioms functionalOntoExponential
#print axioms holesForFanIn_cubic
#print axioms growingFanInExponential
#print axioms unboundedFanInOneLine

end SatResolutionStrong
