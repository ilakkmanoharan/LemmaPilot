import SatResolutionRup

/-! Restrict all variables outside a fixed finite vocabulary to false.
A RUP check can then propagate at most one unit per remaining variable. -/

namespace SatResolutionRupAdditions

open SatResolutionCache (Literal Clause CNF)
open SatResolutionRup (flip Tautological rejected Propagates RupTrace)

def keep (variables : Nat) (c : Clause) : Clause :=
  c.filter fun l => decide (l.1 < variables)

def Survives (variables : Nat) (c : Clause) : Prop :=
  ∀ l ∈ c, variables ≤ l.1 → l.2 = true

noncomputable def project (variables : Nat) (c : Clause) : Option Clause := by
  classical
  exact if Survives variables c then some (keep variables c) else none

noncomputable def projectCNF (variables : Nat) (f : CNF) : CNF :=
  f.filterMap (project variables)

theorem mem_keep {variables : Nat} {l : Literal} {c : Clause} :
    l ∈ keep variables c ↔ l ∈ c ∧ l.1 < variables := by
  simp [keep]

private theorem keepSubset {variables : Nat} {c d : Clause} (sub : c ⊆ d) :
    keep variables c ⊆ keep variables d := by
  intro l hl
  obtain ⟨member, within⟩ := mem_keep.mp hl
  exact mem_keep.mpr ⟨sub member, within⟩

private theorem survivalSubset {variables : Nat} {c d : Clause} (sub : c ⊆ d)
    (alive : Survives variables d) : Survives variables c :=
  fun l hl hx => alive l (sub hl) hx

private theorem survivesCons {variables : Nat} {l : Literal} {c : Clause}
    (head : variables ≤ l.1 → l.2 = true) (rest : Survives variables c) :
    Survives variables (l :: c) := by
  intro x hx outside
  rcases List.mem_cons.mp hx with rfl | mem
  · exact head outside
  · exact rest x mem outside

private theorem keepCons {variables : Nat} {l : Literal} {c : Clause}
    (inside : l.1 < variables) : keep variables (l :: c) = l :: keep variables c := by
  simp [keep, inside]

private theorem dropCons {variables : Nat} {l : Literal} {c : Clause}
    (outside : variables ≤ l.1) : keep variables (l :: c) = keep variables c := by
  simp [keep, Nat.not_lt_of_ge outside]

private theorem rejectProjection (variables : Nat) (guard units : Clause) :
    keep variables (rejected guard units) =
      rejected (keep variables guard) (keep variables units) := by
  induction units with
  | nil => rfl
  | cons l prior ih =>
      change keep variables (flip l :: rejected guard prior) =
        rejected (keep variables guard) (keep variables (l :: prior))
      by_cases inside : l.1 < variables
      · rw [keepCons (l := flip l) inside, keepCons inside, ih]
        rfl
      · have outside := Nat.le_of_not_gt inside
        rw [dropCons (l := flip l) outside, dropCons outside, ih]

private theorem projectedMem {variables : Nat} {c : Clause} {f : CNF}
    (mem : c ∈ f) (alive : Survives variables c) :
    keep variables c ∈ projectCNF variables f := by
  classical
  exact List.mem_filterMap.mpr ⟨c, mem, by simp [project, alive]⟩

private theorem projectWitness {variables : Nat} {c : Clause} {f : CNF}
    (mem : c ∈ projectCNF variables f) :
    ∃ d ∈ f, Survives variables d ∧ c = keep variables d := by
  classical
  obtain ⟨d, hd, eq⟩ := List.mem_filterMap.mp mem
  by_cases alive : Survives variables d
  · exact ⟨d, hd, alive, by simpa [project, alive] using eq.symm⟩
  · simp [project, alive] at eq

def Conflict (f : CNF) (guard : Clause) : Prop :=
  ∃ units, Propagates f guard units ∧
    ∃ reason ∈ f, reason ⊆ rejected guard units

/-- A projected run either encounters an earlier conflict or keeps exactly
    the units whose variables survive the restriction. -/
theorem projectPropagation {variables : Nat} {active : CNF} {guard units : Clause}
    (guardAlive : Survives variables guard) (run : Propagates active guard units) :
    Conflict (projectCNF variables active) (keep variables guard) ∨
    (Survives variables (rejected guard units) ∧
      Propagates (projectCNF variables active) (keep variables guard) (keep variables units)) := by
  induction run with
  | nil => exact .inr ⟨guardAlive, .nil⟩
  | @unit prior l reason _ reasonMem lMem sub fresh freshFlip ih =>
      rcases ih with closed | ⟨alive, keptRun⟩
      · exact .inl closed
      · have extendReason (head : variables ≤ l.1 → l.2 = true) :
          Survives variables reason := survivalSubset sub (survivesCons head alive)
        have projectedFresh {x : Literal} (before : x ∉ rejected guard prior) :
            x ∉ rejected (keep variables guard) (keep variables prior) := by
          rw [← rejectProjection]
          exact fun h => before (mem_keep.mp h).1
        by_cases inside : l.1 < variables
        · have reasonAlive := extendReason (fun outside => by omega)
          have nextAlive : Survives variables (rejected guard (l :: prior)) :=
            survivesCons (l := flip l) (fun outside => by
              change variables ≤ l.1 at outside
              omega) alive
          right
          refine ⟨nextAlive, ?_⟩
          rw [keepCons inside]
          refine .unit keptRun (projectedMem reasonMem reasonAlive)
            (mem_keep.mpr ⟨lMem, inside⟩) ?_ (projectedFresh fresh) (projectedFresh freshFlip)
          have projectSub := keepSubset (variables := variables) sub
          rwa [keepCons inside, rejectProjection] at projectSub
        · have outside := Nat.le_of_not_gt inside
          cases sign : l.2 with
          | true =>
              have reasonAlive := extendReason (fun _ => sign)
              left
              refine ⟨keep variables prior, keptRun, keep variables reason,
                projectedMem reasonMem reasonAlive, ?_⟩
              have projectSub := keepSubset (variables := variables) sub
              rwa [dropCons outside, rejectProjection] at projectSub
          | false =>
              right
              have nextAlive : Survives variables (rejected guard (l :: prior)) :=
                survivesCons (l := flip l) (fun _ => by simp [SatResolutionRup.flip, sign]) alive
              exact ⟨nextAlive, by simpa [dropCons outside] using keptRun⟩

theorem projectConflict {variables : Nat} {active : CNF} {guard : Clause}
    (alive : Survives variables guard) (conflict : Conflict active guard) :
    Conflict (projectCNF variables active) (keep variables guard) := by
  obtain ⟨units, steps, reason, hr, sub⟩ := conflict
  rcases projectPropagation alive steps with early | ⟨survived, propagation⟩
  · exact early
  · refine ⟨keep variables units, propagation, keep variables reason,
      projectedMem hr (survivalSubset sub survived), ?_⟩
    have covered := keepSubset (variables := variables) sub
    rwa [rejectProjection] at covered

private theorem propagatedVariablesNodup {active : CNF} {guard units : Clause}
    (run : Propagates active guard units) : (units.map Prod.fst).Nodup := by
  induction run with
  | nil => simp
  | @unit prior l reason _ _ _ _ fresh freshFlip ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro repeated
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp repeated
      have priorFalse : flip p ∈ rejected guard prior :=
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rcases p with ⟨pv, pb⟩
      rcases l with ⟨lv, lb⟩
      change pv = lv at eq
      subst pv
      cases pb <;> cases lb
      · exact freshFlip priorFalse
      · exact fresh priorFalse
      · exact fresh priorFalse
      · exact freshFlip priorFalse

private theorem propagatedInRange {variables : Nat} {active : CNF} {guard units : Clause}
    (run : Propagates (projectCNF variables active) guard units) :
    ∀ l ∈ units, l.1 < variables := by
  induction run with
  | nil => simp
  | @unit prior l reason _ reasonMem literalMem _ _ _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | earlier
      · obtain ⟨c, _, _, rfl⟩ := projectWitness reasonMem
        exact (mem_keep.mp literalMem).2
      · exact ih u earlier

theorem projectedPropagationBudget {variables : Nat} {active : CNF} {guard units : Clause}
    (run : Propagates (projectCNF variables active) guard units) :
    units.length ≤ variables := by
  have covered : units.map Prod.fst ⊆ List.range variables := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (propagatedInRange run l hl)
  simpa using (propagatedVariablesNodup run).length_le_of_subset covered

private theorem keepTautological {variables : Nat} {c : Clause}
    (alive : Survives variables c) (taut : Tautological c) :
    Tautological (keep variables c) := by
  obtain ⟨l, hl, partner⟩ := taut
  have inside : l.1 < variables := by
    apply Nat.lt_of_not_ge
    intro outside
    have yes := alive l hl outside
    have no := alive (flip l) partner outside
    simp [SatResolutionRup.flip, yes] at no
  exact ⟨l, mem_keep.mpr ⟨hl, inside⟩, mem_keep.mpr ⟨partner, inside⟩⟩

private theorem keepNonTautological {variables : Nat} {c : Clause}
    (consistent : ¬ Tautological c) : ¬ Tautological (keep variables c) :=
  fun ⟨l, hl, partner⟩ => consistent ⟨l, (mem_keep.mp hl).1, (mem_keep.mp partner).1⟩

/-- The index counts additions, including tautological additions. Deletions
    are free. There is no bound on the variables used by learned clauses. -/
inductive AddTrace (base : CNF) : Nat → CNF → Prop
  | start : AddTrace base 0 base
  | delete {cost : Nat} {active kept : CNF} :
      AddTrace base cost active → kept ⊆ active → AddTrace base cost kept
  | tautology {cost : Nat} {active : CNF} {guard : Clause} :
      AddTrace base cost active → Tautological guard → AddTrace base (cost + 1) (guard :: active)
  | learn {cost : Nat} {active : CNF} {guard : Clause} :
      AddTrace base cost active → ¬ Tautological guard → Conflict active guard →
      AddTrace base (cost + 1) (guard :: active)

/-- Assign all fresh variables false, then charge at most the vocabulary
    size in unit propagation to each surviving clause addition. -/
theorem projectTrace {base active : CNF} {adds : Nat}
    (run : AddTrace base adds active) (variables : Nat) :
    ∃ cost ≤ adds * variables,
      RupTrace (projectCNF variables base) cost (projectCNF variables active) := by
  classical
  induction run with
  | start => exact ⟨0, by simp, .start⟩
  | delete _ contained ih =>
      obtain ⟨cost, budget, proof⟩ := ih
      refine ⟨cost, budget, .delete proof ?_⟩
      intro c hc
      obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp hc
      exact List.mem_filterMap.mpr ⟨z, contained hz, eq⟩
  | @tautology adds active guard _ taut ih =>
      obtain ⟨cost, budget, proof⟩ := ih
      have budget' : cost ≤ (adds + 1) * variables := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      by_cases alive : Survives variables guard
      · refine ⟨cost, budget', ?_⟩
        simpa [projectCNF, project, alive] using RupTrace.tautology proof
          (keepTautological alive taut)
      · exact ⟨cost, budget', by simpa [projectCNF, project, alive] using proof⟩
  | @learn adds active guard _ consistent conflict ih =>
      obtain ⟨cost, budget, proof⟩ := ih
      by_cases alive : Survives variables guard
      · obtain ⟨units, propagated, reason, mem, rejects⟩ := projectConflict alive conflict
        refine ⟨cost + units.length, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add budget (projectedPropagationBudget propagated)
        · simpa [projectCNF, project, alive] using RupTrace.learn proof
            (keepNonTautological (variables := variables) consistent) propagated mem rejects
      · refine ⟨cost, ?_, by simpa [projectCNF, project, alive] using proof⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega

open SatResolutionPigeonhole (pigeons holes pairs var formula)

def vocabulary (n : Nat) : Nat := (n + 1) * n

private theorem pairEndpoints {rows : List Nat} {p q : Nat} (h : (p, q) ∈ pairs rows) :
    p ∈ rows ∧ q ∈ rows := by
  induction rows with
  | nil => simp [pairs] at h
  | cons x xs ih =>
      rcases List.mem_append.mp h with fromHead | fromTail
      · obtain ⟨y, hy, eq⟩ := List.mem_map.mp fromHead
        cases eq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
      · exact ⟨List.mem_cons_of_mem _ (ih fromTail).1, List.mem_cons_of_mem _ (ih fromTail).2⟩

private theorem varInRange {n p h : Nat} (row : p ∈ pigeons n) (hole : h ∈ holes n) :
    var n p h < vocabulary n := by
  have hp : p ≤ n := Nat.le_of_lt_succ (List.mem_range.mp row)
  have hh : h < n := List.mem_range.mp hole
  rw [vocabulary, Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n hp) hh

private theorem pigeonholeLiteralBound {n : Nat} {c : Clause} (hc : c ∈ formula n)
    {l : Literal} (hl : l ∈ c) : l.1 < vocabulary n := by
  rcases List.mem_append.mp hc with rowClause | collisionClause
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp rowClause
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
    exact varInRange hp hh
  · obtain ⟨⟨p, q⟩, hpair, sharedHole⟩ := List.mem_flatMap.mp collisionClause
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp sharedHole
    have ⟨hp, hq⟩ := pairEndpoints hpair
    rcases (show l = (var n p h, false) ∨ l = (var n q h, false) by simpa using hl)
      with rfl | rfl
    · exact varInRange hp hh
    · exact varInRange hq hh

theorem projectPigeonhole (n : Nat) :
    projectCNF (vocabulary n) (formula n) = formula n := by
  classical
  have all (c : Clause) (hc : c ∈ formula n) : project (vocabulary n) c = some c := by
    have survives : Survives (vocabulary n) c := by
      intro l hl outside
      have inside := pigeonholeLiteralBound hc hl
      omega
    have same : keep (vocabulary n) c = c :=
      List.filter_eq_self.mpr fun _ hl => decide_eq_true (pigeonholeLiteralBound hc hl)
    simp [project, survives, same]
  have mapId {f : CNF} (keepAll : ∀ c ∈ f, project (vocabulary n) c = some c) :
      f.filterMap (project (vocabulary n)) = f := by
    induction f with
    | nil => rfl
    | cons c f ih =>
        rw [List.filterMap_cons, keepAll c List.mem_cons_self]
        simp [ih (fun d hd => keepAll d (List.mem_cons_of_mem _ hd))]
  exact mapId all

/-- The product lower bound holds for arbitrary fresh variables in the
    original proof. Only variables of the input CNF are charged. -/
theorem pigeonholeAdditionProduct {n m adds : Nat} (positive : 0 < m)
    (enough : 144 * m ≤ n) {active : CNF} (run : AddTrace (formula n) adds active)
    (empty : [] ∈ active) : 2 ^ m ≤ adds * vocabulary n := by
  obtain ⟨cost, budget, proof⟩ := projectTrace run (vocabulary n)
  rw [projectPigeonhole] at proof
  have emptyProjected : [] ∈ projectCNF (vocabulary n) active :=
    projectedMem empty (by simp [Survives])
  exact Nat.le_trans (SatResolutionRup.pigeonholeRupExponential
    positive enough proof emptyProjected) budget

private theorem squareStep (x : Nat) (atLeastThree : 3 ≤ x) :
    (x + 1) * (x + 1) ≤ 2 * (x * x) := by
  have triple := Nat.mul_le_mul_right x atLeastThree
  rw [Nat.add_mul, Nat.mul_add x, Nat.one_mul, Nat.mul_one]
  omega

private theorem vocabularyGrowth (m : Nat) (large : 32 ≤ m) :
    131072 * ((m + 1) * (m + 1)) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases before : 32 ≤ k
      · have previous := ih before
        have step := Nat.mul_le_mul_left 131072 (squareStep (k + 1) (by omega))
        calc
          _ ≤ 131072 * (2 * ((k + 1) * (k + 1))) := step
          _ = (131072 * ((k + 1) * (k + 1))) * 2 := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 previous
          _ = 2 ^ (k + 1) := (Nat.pow_succ _ _).symm
      · have eq : k = 31 := by omega
        subst k
        decide

/-- With n holes, at least 2^(n/288) additions are necessary once n ≥ 9216,
    including when the proof uses variables outside the input vocabulary. -/
theorem pigeonholeAdditionExponential {n adds : Nat} (large : 9216 ≤ n) {active : CNF}
    (run : AddTrace (formula n) adds active) (empty : [] ∈ active) :
    2 ^ (n / 288) ≤ adds := by
  let m := n / 288
  have decomposition : 288 * m + n % 288 = n := Nat.div_add_mod n 288
  have remainder := Nat.mod_lt n (show 0 < 288 by decide)
  have mLarge : 32 ≤ m := by omega
  have fits : 144 * (2 * m) ≤ n := by omega
  have upper : n + 1 ≤ 288 * (m + 1) := by omega
  have vocab : vocabulary n ≤ 2 ^ m := by
    calc
      _ ≤ (288 * (m + 1)) * (288 * (m + 1)) :=
        Nat.mul_le_mul upper (by omega)
      _ = 82944 * ((m + 1) * (m + 1)) := by
        calc
          _ = (288 * 288) * ((m + 1) * (m + 1)) := by
            ac_rfl
          _ = _ := rfl
      _ ≤ 131072 * ((m + 1) * (m + 1)) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := vocabularyGrowth m mLarge
  have bound := pigeonholeAdditionProduct (m := 2 * m) (by omega) fits run empty
  have product : 2 ^ m * 2 ^ m ≤ adds * 2 ^ m := by
    rw [← Nat.pow_add, ← Nat.two_mul]
    exact Nat.le_trans bound (Nat.mul_le_mul_left adds vocab)
  exact Nat.le_of_mul_le_mul_right product (Nat.pow_pos (by decide))

#print axioms projectConflict
#print axioms projectTrace
#print axioms pigeonholeAdditionProduct
#print axioms pigeonholeAdditionExponential

end SatResolutionRupAdditions
