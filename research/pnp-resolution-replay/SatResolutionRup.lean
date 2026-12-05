import SatResolutionRestriction

/-! Compile reverse unit propagation by walking each conflict backwards.
The length budget charges only propagated units, not input clauses,
assumptions, deletions, or final conflict tests. -/

namespace SatResolutionRup

open SatResolutionCache (Literal Clause CNF)
open SatResolutionDag (Trace Step)
open SatResolutionSlice (PureTrace resolvent)

def flip (l : Literal) : Literal := (l.1, !l.2)

@[simp] theorem flip_flip (l : Literal) : flip (flip l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

def Tautological (c : Clause) : Prop :=
  ∃ l ∈ c, flip l ∈ c

/-- The literals falsified by the negated proposed clause and the units
    propagated so far. The most recent propagation is at the front. -/
def rejected (guard : Clause) (units : List Literal) : Clause :=
  units.map flip ++ guard

/-- Ordered unit propagation with explicit reasons. The distinguished
    literal is fresh under the preceding partial assignment; every other
    literal of the reason is already false. -/
inductive Propagates (active : CNF) (guard : Clause) : List Literal → Prop
  | nil : Propagates active guard []
  | unit {earlier : List Literal} {l : Literal} {reason : Clause} :
      Propagates active guard earlier →
      reason ∈ active → l ∈ reason → reason ⊆ l :: rejected guard earlier →
      l ∉ rejected guard earlier → flip l ∉ rejected guard earlier →
      Propagates active guard (l :: earlier)

private theorem consistentCons {clause : Clause} {l : Literal}
    (consistent : ¬ Tautological clause) (fresh : flip l ∉ clause) :
    ¬ Tautological (l :: clause) := by
  rintro ⟨x, hx, hf⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases List.mem_cons.mp hf with eq | hf
    · rcases x with ⟨v, b⟩
      cases b <;> simp [flip] at eq
    · exact fresh hf
  · rcases List.mem_cons.mp hf with eq | hf
    · have same := congrArg flip eq
      rw [flip_flip] at same
      exact fresh (same ▸ hx)
    · exact consistent ⟨x, hx, hf⟩

theorem Propagates.consistent {active : CNF} {guard : Clause} {units : List Literal}
    (run : Propagates active guard units) (guardOK : ¬ Tautological guard) :
    ¬ Tautological (rejected guard units) := by
  induction run with
  | nil => exact guardOK
  | @unit earlier l _ _ _ _ _ fresh _ ih =>
      change ¬ Tautological (flip l :: rejected guard earlier)
      exact consistentCons ih (by simpa only [flip_flip] using fresh)

private theorem notTautOfSubset {c d : Clause} (sub : c ⊆ d)
    (consistent : ¬ Tautological d) : ¬ Tautological c :=
  fun ⟨l, inC, also⟩ => consistent ⟨l, sub inC, sub also⟩

/-- Each active input is either tautological or is represented by an
    available subclause. Tautologies never serve as live unit reasons. -/
def Represents (active available : CNF) : Prop :=
  ∀ c ∈ active, Tautological c ∨ ∃ d ∈ available, d ⊆ c

private theorem represented {active available : CNF} (covers : Represents active available)
    {c : Clause} (mem : c ∈ active) (live : ¬ Tautological c) :
    ∃ d ∈ available, d ⊆ c :=
  (covers c mem).resolve_left live

private theorem resolveRejected {available : CNF} {reason conflict falseLits : Clause} {l : Literal}
    (hr : reason ∈ available) (hc : conflict ∈ available)
    (reasonSub : reason ⊆ l :: falseLits) (conflictSub : conflict ⊆ flip l :: falseLits) :
    Step available falseLits := by
  have merge : falseLits ++ falseLits ⊆ falseLits :=
    fun _ h => (List.mem_append.mp h).elim id id
  rcases l with ⟨v, b⟩
  cases b with
  | true => exact .resolve hr hc reasonSub conflictSub merge
  | false => exact .resolve hc hr conflictSub reasonSub merge

/-- Reverse conflict analysis. Each propagated unit contributes at most
    one inference, even when its reason contains many other literals. -/
theorem unwind {base active : CNF} {guard : Clause} {units : List Literal}
    (run : Propagates active guard units) (guardOK : ¬ Tautological guard)
    {earlier : CNF} (proof : Trace base earlier) (covers : Represents active (earlier ++ base))
    {conflict : Clause} (mem : conflict ∈ earlier ++ base)
    (falseClause : conflict ⊆ rejected guard units) :
    ∃ lines, Trace base lines ∧ lines.length ≤ earlier.length + units.length ∧
      earlier ++ base ⊆ lines ++ base ∧
      ∃ d ∈ lines ++ base, d ⊆ guard := by
  induction run generalizing earlier conflict with
  | nil => exact ⟨earlier, proof, by simp, fun _ h => h, ⟨conflict, mem, falseClause⟩⟩
  | @unit prior l reason chain reasonMem _ reasonSub _ notNeg ih =>
      have okay := chain.consistent guardOK
      have reasonOK := notTautOfSubset reasonSub (consistentCons okay notNeg)
      obtain ⟨witness, inScope, sub⟩ := represented covers reasonMem reasonOK
      have step := resolveRejected inScope mem (fun _ h => reasonSub (sub h)) falseClause
      have retained : earlier ++ base ⊆ (rejected guard prior :: earlier) ++ base :=
        fun _ h => List.mem_cons_of_mem _ h
      have covers' : Represents active ((rejected guard prior :: earlier) ++ base) := by
        intro c hc
        rcases covers c hc with taut | ⟨d, hd, strong⟩
        · exact .inl taut
        · exact .inr ⟨d, retained hd, strong⟩
      obtain ⟨lines, trace, bound, subset, conclusion⟩ :=
        ih (.add proof step) covers' List.mem_cons_self (fun _ h => h)
      refine ⟨lines, trace, ?_, fun _ h => subset (retained h), conclusion⟩
      simp only [List.length_cons] at bound ⊢
      omega

/-- RUP with deletions and freely admissible tautologies. The index is the
    number of propagated units, excluding a check that detects conflict. -/
inductive RupTrace (base : CNF) : Nat → CNF → Prop
  | start : RupTrace base 0 base
  | delete {cost : Nat} {active kept : CNF} :
      RupTrace base cost active → kept ⊆ active → RupTrace base cost kept
  | tautology {cost : Nat} {active : CNF} {guard : Clause} :
      RupTrace base cost active → Tautological guard → RupTrace base cost (guard :: active)
  | learn {cost : Nat} {active : CNF} {guard conflict : Clause} {units : List Literal} :
      RupTrace base cost active → ¬ Tautological guard → Propagates active guard units →
      conflict ∈ active → conflict ⊆ rejected guard units →
      RupTrace base (cost + units.length) (guard :: active)

theorem compile {base active : CNF} {cost : Nat} (run : RupTrace base cost active) :
    ∃ lines, Trace base lines ∧ lines.length ≤ cost ∧ Represents active (lines ++ base) := by
  induction run with
  | start => exact ⟨[], .nil, by simp, fun d hd => .inr ⟨d, hd, fun _ h => h⟩⟩
  | delete _ kept ih =>
      obtain ⟨lines, proof, bound, covers⟩ := ih
      exact ⟨lines, proof, bound, fun d hd => covers d (kept hd)⟩
  | tautology _ taut ih =>
      obtain ⟨lines, proof, bound, covers⟩ := ih
      refine ⟨lines, proof, bound, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | earlier
      · exact .inl taut
      · exact covers d earlier
  | learn _ consistent propagation member falseClause ih =>
      obtain ⟨earlier, proof, bound, covers⟩ := ih
      have conflictOK := notTautOfSubset falseClause (propagation.consistent consistent)
      obtain ⟨conflict, found, sub⟩ := represented covers member conflictOK
      obtain ⟨lines, trace, len, retains, conclusion⟩ :=
        unwind propagation consistent proof covers found (fun _ h => falseClause (sub h))
      refine ⟨lines, trace, Nat.le_trans len (Nat.add_le_add_right bound _), ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | earlierMem
      · exact .inr conclusion
      · rcases covers d earlierMem with taut | ⟨c, hc, covered⟩
        · exact .inl taut
        · exact .inr ⟨c, retains hc, covered⟩

/-- A whole RUP refutation compiles to at most one ordinary pure resolution
    line per propagated unit. A zero-propagation RUP addition contributes
    no lines because it can retain a subclause already available. -/
theorem compileRefutation {base active : CNF} {cost : Nat}
    (run : RupTrace base cost active) (empty : [] ∈ active) :
    ∃ pure, PureTrace base pure ∧ pure.length ≤ cost ∧ [] ∈ pure ++ base := by
  obtain ⟨lines, trace, bound, covers⟩ := compile run
  obtain ⟨d, hd, sub⟩ := represented covers empty (by simp [Tautological])
  have eq : d = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ h => by simpa using sub h
  obtain ⟨pure, checked, len, contradiction⟩ :=
    SatResolutionSlice.removeWeakeningRefutation trace (eq ▸ hd)
  exact ⟨pure, checked, Nat.le_trans len bound, contradiction⟩

private theorem coveredByPivot {parent rest : Clause} (pivot : Literal)
    (filtered : parent.filter (· != pivot) ⊆ rest) :
    parent ⊆ pivot :: rest := by
  intro l hl
  by_cases same : l = pivot
  · subst l
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (filtered (List.mem_filter.mpr ⟨hl, by simp [same]⟩))

private theorem learnResolvent {base active : CNF} {cost v : Nat} {p q : Clause}
    (prior : RupTrace base cost active) (hp : p ∈ active) (hq : q ∈ active)
    (positive : (v, true) ∈ p) :
    ∃ extra ≤ 1, RupTrace base (cost + extra) (resolvent v p q :: active) := by
  classical
  let c := resolvent v p q
  have pSub : p ⊆ (v, true) :: c :=
    coveredByPivot _ (fun _ h => List.mem_append.mpr (.inl h))
  have qSub : q ⊆ (v, false) :: c :=
    coveredByPivot _ (fun _ h => List.mem_append.mpr (.inr h))
  by_cases taut : Tautological c
  · exact ⟨0, by decide, .tautology prior taut⟩
  · by_cases hasPos : (v, true) ∈ c
    · have sub : p ⊆ c := by
        intro l hl
        rcases List.mem_cons.mp (pSub hl) with rfl | member
        · exact hasPos
        · exact member
      exact ⟨0, by decide, .learn prior taut (units := []) .nil hp sub⟩
    · by_cases hasNeg : (v, false) ∈ c
      · have sub : q ⊆ c := by
          intro l hl
          rcases List.mem_cons.mp (qSub hl) with rfl | member
          · exact hasNeg
          · exact member
        exact ⟨0, by decide, .learn prior taut (units := []) .nil hq sub⟩
      · have step : Propagates active c [(v, true)] :=
          .unit .nil hp positive pSub hasPos hasNeg
        exact ⟨1, by decide, .learn prior taut step hq qSub⟩

/-- Conversely, each pure resolution line is a RUP addition that needs at
    most one propagated unit. -/
theorem fromPure {base lines : CNF} (proof : PureTrace base lines) :
    ∃ cost ≤ lines.length, RupTrace base cost (lines ++ base) := by
  induction proof with
  | nil => exact ⟨0, by decide, .start⟩
  | @resolve prior p q v _ hp hq pos _ ih =>
      obtain ⟨cost, bound, trace⟩ := ih
      obtain ⟨extra, one, run⟩ := learnResolvent trace hp hq pos
      exact ⟨cost + extra, Nat.add_le_add bound one, run⟩

/-- The same budget bounds a pure resolution refutation exactly when it
    bounds the propagated-unit count of a RUP refutation. -/
theorem equalBudget (base : CNF) (budget : Nat) :
    (∃ lines, PureTrace base lines ∧ lines.length ≤ budget ∧ [] ∈ lines ++ base) ↔
    (∃ cost active, RupTrace base cost active ∧ cost ≤ budget ∧ [] ∈ active) := by
  constructor
  · rintro ⟨lines, proof, size, empty⟩
    obtain ⟨cost, count, run⟩ := fromPure proof
    exact ⟨cost, lines ++ base, run, Nat.le_trans count size, empty⟩
  · rintro ⟨cost, active, run, count, empty⟩
    obtain ⟨lines, proof, size, contradiction⟩ := compileRefutation run empty
    exact ⟨lines, proof, Nat.le_trans size count, contradiction⟩

/-- The pigeonhole lower bound charges propagated units only. -/
theorem pigeonholeRupExponential {n m cost : Nat} (positive : 0 < m)
    (enough : 144 * m ≤ n) {active : CNF}
    (run : RupTrace (SatResolutionPigeonhole.formula n) cost active)
    (empty : [] ∈ active) : 2 ^ m ≤ cost := by
  obtain ⟨pure, proof, size, contradiction⟩ := compileRefutation run empty
  exact Nat.le_trans (SatResolutionRestriction.pigeonholeExponentialOfLe
    positive enough proof contradiction) size

theorem pigeonholeRupSuperpolynomial (c d : Nat) :
    ∃ n : Nat, ∀ {cost : Nat} {active : CNF},
      RupTrace (SatResolutionPigeonhole.formula n) cost active → [] ∈ active →
      c * (SatResolutionPigeonhole.size (SatResolutionPigeonhole.formula n) + 1) ^ d < cost := by
  obtain ⟨m, pos, bound⟩ := SatResolutionRestriction.polynomialVsExponential c d
  exact ⟨144 * m, fun run empty =>
    Nat.lt_of_lt_of_le bound (pigeonholeRupExponential pos (Nat.le_refl _) run empty)⟩

#print axioms compileRefutation
#print axioms equalBudget
#print axioms pigeonholeRupExponential
#print axioms pigeonholeRupSuperpolynomial

end SatResolutionRup
