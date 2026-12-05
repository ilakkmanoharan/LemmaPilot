import SatResolutionSlice

namespace SatResolutionParameters

open SatResolutionCache (Literal Clause CNF renameClause restrict)
open SatResolutionSlice (PureTrace resolvent relevantGuard BoundedReplay)

/-- Unit propagation must set each variable true, while the long clause
    requires at least one variable to be false. -/
def negative (n : Nat) : Clause := (List.range n).map (·, false)
def units (n : Nat) : CNF := (List.range n).map fun i => [(i, true)]
def formula (n : Nat) : CNF := negative n :: units n

private theorem negative_nodup (n : Nat) : (negative n).Nodup := by
  rw [negative, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
  intro a b ne eq
  exact ne (congrArg Prod.fst eq)

private theorem negative_only {n : Nat} {l : Literal} (h : l ∈ negative n) :
    l.2 = false := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- Removing a selected pivot from a duplicate-free clause deletes at most
    one literal. -/
private theorem filter_ne_length {p : Clause} (unique : p.Nodup) (l : Literal) :
    p.length ≤ (p.filter (· != l)).length + 1 := by
  have cover : p ⊆ l :: p.filter (· != l) := by
    intro x mem
    by_cases eq : x = l
    · subst x
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem, by simp [eq]⟩)
  have bound := unique.length_le_of_subset cover
  simpa [Nat.add_comm] using bound

private def Shape (n k : Nat) (c : Clause) : Prop :=
  (∃ v, c = [(v, true)]) ∨
    (c.Nodup ∧ c ⊆ negative n ∧ n ≤ c.length + k)

private theorem Shape.next {n k : Nat} {c : Clause} (old : Shape n k c) :
    Shape n (k + 1) c := by
  rcases old with h | ⟨unique, sub, size⟩
  · exact .inl h
  · exact .inr ⟨unique, sub, by omega⟩

private theorem baseShape {n : Nat} {c : Clause} (mem : c ∈ formula n) : Shape n 0 c := by
  rcases List.mem_cons.mp mem with rfl | unit
  · exact .inr ⟨negative_nodup _, fun _ h => h, by simp [negative]⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp unit
    exact .inl ⟨v, rfl⟩

private theorem resolventShape {n k v : Nat} {p q : Clause}
    (left : Shape n k p) (right : Shape n k q)
    (pos : (v, true) ∈ p) (neg : (v, false) ∈ q) :
    Shape n (k + 1) (resolvent v p q) := by
  have single : p = [(v, true)] := by
    rcases left with ⟨x, rfl⟩ | ⟨_, sub, _⟩
    · simp only [List.mem_singleton, Prod.mk.injEq, and_true] at pos
      subst x
      rfl
    · have impossible := negative_only (sub pos)
      contradiction
  obtain ⟨unique, sub, size⟩ : q.Nodup ∧ q ⊆ negative n ∧ n ≤ q.length + k := by
    rcases right with ⟨x, rfl⟩ | h
    · simp at neg
    · exact h
  have eq : resolvent v p q = q.filter (· != (v, false)) := by simp [resolvent, single]
  rw [eq]
  have filtered := List.filter_sublist (l := q) (p := (· != (v, false)))
  have shrink : q.length ≤ (q.filter (· != (v, false))).length + 1 :=
    filter_ne_length unique (v, false)
  refine .inr ⟨filtered.nodup unique, fun _ hl => sub (filtered.subset hl), ?_⟩
  exact Nat.le_trans size (by omega)

private theorem traceShape {n : Nat} {lines : CNF} (proof : PureTrace (formula n) lines) :
    ∀ c ∈ lines ++ formula n, Shape n lines.length c := by
  induction proof with
  | nil => exact fun _ h => baseShape h
  | resolve _ hp hq positive negative ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | earlier
      · exact resolventShape (ih _ hp) (ih _ hq) positive negative
      · exact (ih c earlier).next

/-- Every pure refutation uses at least one line per variable. -/
theorem pureLowerBound {n : Nat} {lines : CNF} (proof : PureTrace (formula n) lines)
    (empty : [] ∈ lines ++ formula n) : n ≤ lines.length := by
  rcases traceShape proof [] empty with ⟨_, eq⟩ | ⟨_, _, len⟩
  · contradiction
  · simpa using len

theorem replayTradeoff {n : Nat} {ordinary parts lines : CNF} {footprint : Clause}
    (run : BoundedReplay (formula n) ordinary parts footprint lines)
    (empty : [] ∈ lines ++ formula n) :
    n ≤ ordinary.length + (parts.length + 1) * 2 ^ footprint.length :=
  SatResolutionSlice.lowerBoundTransfers run empty (fun _ => pureLowerBound)

/-- In particular, no one triple of absolute bounds covers every member of
    the family, whichever steps the replay chooses to keep. -/
theorem excludesFixedBudgets (a m s : Nat) {ordinary parts lines : CNF} {footprint : Clause}
    (run : BoundedReplay (formula (a + (m + 1) * 2 ^ s + 1))
      ordinary parts footprint lines)
    (empty : [] ∈ lines ++ formula (a + (m + 1) * 2 ^ s + 1))
    (hA : ordinary.length ≤ a) (hM : parts.length ≤ m) (hS : footprint.length ≤ s) :
    False := by
  have bound := replayTradeoff run empty
  have power : 2 ^ footprint.length ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hS
  have product : (parts.length + 1) * 2 ^ footprint.length ≤ (m + 1) * 2 ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ hM) power
  omega

/-- Restricting every variable to true leaves precisely one empty clause.
    Its matching input is the long negative clause. -/
theorem allTrueResidual (n : Nat) :
    restrict (fun _ => true) (fun _ => true) (formula n) = [[]] := by
  have noTrue : (negative n).any (fun l => true && (true == l.2)) = false := by
    cases eq : (negative n).any (fun l => true && (true == l.2))
    · rfl
    · obtain ⟨l, hl, accepted⟩ := List.any_eq_true.mp eq
      simp [negative_only hl] at accepted
  have noUnits : (units n).filter
      (fun c => !c.any (fun l => true && (true == l.2))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨mem, live⟩ := List.mem_filter.mp hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    simp at live
  rw [restrict, formula, List.filter_cons, noTrue, noUnits]
  simp

theorem fixedHitFootprint {n : Nat} {witnesses : CNF} {footprint : Clause}
    (inFormula : witnesses ⊆ formula n)
    (hasMatch : ∃ e ∈ witnesses, e.any (fun l => true && (true == l.2)) = false)
    (inFootprint : (relevantGuard (fun _ => true) witnesses).Sublist footprint) :
    n ≤ footprint.length := by
  obtain ⟨e, he, live⟩ := hasMatch
  have eq : e = negative n := by
    rcases List.mem_cons.mp (inFormula he) with rfl | unit
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp unit
      simp at live
  have covered : negative n ⊆ relevantGuard (fun _ => true) witnesses := by
    intro l hl
    exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨e, he, eq.symm ▸ hl⟩, rfl⟩
  have len := (negative_nodup n).length_le_of_subset (fun _ h => inFootprint.subset (covered h))
  simpa [negative] using len

private theorem negative_succ (n : Nat) :
    negative (n + 1) = negative n ++ [(n, false)] := by
  simp [negative, List.range_succ]

/-- With a different proof, the same family can keep both cache parameters
    empty and spend exactly n ordinary steps. -/
theorem ordinaryPrefix (n k : Nat) (hk : k ≤ n) :
    ∃ lines, BoundedReplay (formula n) ((List.range n).map negative) [] [] lines ∧
      lines.length = k ∧ negative (n - k) ∈ lines ++ formula n := by
  induction k with
  | zero => exact ⟨[], .nil, rfl, by simp [formula]⟩
  | succ k ih =>
      obtain ⟨lines, replay, len, recent⟩ := ih (by omega)
      let pivot := n - (k + 1)
      have oldWidth : n - k = pivot + 1 := by dsimp [pivot]; omega
      have inRange : pivot < n := by dsimp [pivot]; omega
      have pos : [(pivot, true)] ∈ lines ++ formula n := by
        apply List.mem_append.mpr
        right
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pivot, List.mem_range.mpr inRange, rfl⟩)
      have neg : negative (pivot + 1) ∈ lines ++ formula n := oldWidth ▸ recent
      have cover : negative (pivot + 1) ⊆ (pivot, false) :: negative pivot := by
        rw [negative_succ]
        intro l hl
        rcases List.mem_append.mp hl with preceding | last
        · exact List.mem_cons_of_mem _ preceding
        · have eq : l = (pivot, false) := List.mem_singleton.mp last
          subst l
          exact List.mem_cons_self
      have step : SatResolutionDag.Step (lines ++ formula n) (negative pivot) :=
        .resolve (a := []) (b := negative pivot) pos neg (fun _ h => h) cover (fun _ h => h)
      have counted : negative pivot ∈ (List.range n).map negative :=
        List.mem_map.mpr ⟨pivot, List.mem_range.mpr inRange, rfl⟩
      exact ⟨negative pivot :: lines, .ordinaryStep replay step counted,
        by simp [len], List.mem_cons_self⟩

theorem ordinaryRefutation (n : Nat) :
    ∃ lines, BoundedReplay (formula n) ((List.range n).map negative) [] [] lines ∧
      lines.length = n ∧ [] ∈ lines ++ formula n := by
  obtain ⟨lines, run, len, last⟩ := ordinaryPrefix n n (Nat.le_refl n)
  exact ⟨lines, run, len, by simpa [negative] using last⟩

theorem pureExact (n : Nat) :
    ∃ lines, PureTrace (formula n) lines ∧ [] ∈ lines ++ formula n ∧ lines.length = n := by
  obtain ⟨lines, run, len, empty⟩ := ordinaryRefutation n
  obtain ⟨proof, _⟩ := run.traceAndSupport
  obtain ⟨pure, checked, noLarger, hasEmpty⟩ :=
    SatResolutionSlice.removeWeakeningRefutation proof empty
  exact ⟨pure, checked, hasEmpty,
    Nat.le_antisymm (len ▸ noLarger) (pureLowerBound checked hasEmpty)⟩

private def assignedBelow (pivot x : Nat) : Bool := decide (x < pivot)

private theorem prefixAssigned {pivot : Nat} {l : Literal} (mem : l ∈ negative pivot) :
    assignedBelow pivot l.1 = true := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
  exact decide_eq_true (List.mem_range.mp hv)

private theorem trimmedStepGuard (pivot : Nat) :
    relevantGuard (assignedBelow pivot) [negative (pivot + 1), [(pivot, true)]] =
      negative pivot := by
  have takeAll : (negative pivot).filter (fun l => assignedBelow pivot l.1) = negative pivot :=
    List.filter_eq_self.mpr fun _ h => prefixAssigned h
  simp only [relevantGuard, List.flatten_cons, List.flatten_nil, List.append_nil,
    negative_succ, List.filter_append]
  rw [takeAll]
  simp [assignedBelow]

private theorem keepNextNegative (pivot : Nat) :
    (negative (pivot + 1)).filter (fun l => !assignedBelow pivot l.1) = [(pivot, false)] := by
  have takeNone : (negative pivot).filter (fun l => !assignedBelow pivot l.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l mem
    simp [prefixAssigned mem]
  rw [negative_succ, List.filter_append, takeNone]
  simp [assignedBelow]

/-- Reuse one one-line contradiction on a different pivot at each hit.
    Its only renamed proof body is the empty clause. -/
theorem cachePrefix (n k : Nat) (hk : k ≤ n) :
    ∃ lines, BoundedReplay (formula n) [] [[]] (negative (n - 1)) lines ∧
      lines.length = 2 * k ∧ negative (n - k) ∈ lines ++ formula n := by
  induction k with
  | zero => exact ⟨[], .nil, rfl, by simp [formula]⟩
  | succ k ih =>
      obtain ⟨lines, replay, len, recent⟩ := ih (by omega)
      let pivot := n - (k + 1)
      have inRange : pivot < n := by dsimp [pivot]; omega
      have oldWidth : n - k = pivot + 1 := by dsimp [pivot]; omega
      have negativeMem : negative (pivot + 1) ∈ lines ++ formula n := oldWidth ▸ recent
      have positiveMem : [(pivot, true)] ∈ lines ++ formula n := by
        apply List.mem_append.mpr
        right
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pivot, List.mem_range.mpr inRange, rfl⟩)
      let witness : CNF := [negative (pivot + 1), [(pivot, true)]]
      have available : witness ⊆ lines ++ formula n := by
        intro d hd
        rcases (show d = negative (pivot + 1) ∨ d = [(pivot, true)] from by
          simpa [witness] using hd) with rfl | rfl
        · exact negativeMem
        · exact positiveMem
      have matchPremises : ∀ d ∈ SatResolutionDag.GuardFamily.conflict 0, ∃ e ∈ witness,
          e.filter (fun l => !assignedBelow pivot l.1) ⊆ renameClause (fun _ => pivot) d := by
        intro d hd
        rcases (show d = [(0, true)] ∨ d = [(0, false)] from by
          simpa [SatResolutionDag.GuardFamily.conflict] using hd) with rfl | rfl
        · exact ⟨[(pivot, true)], by simp [witness], by simp [assignedBelow, renameClause]⟩
        · exact ⟨negative (pivot + 1), by simp [witness],
            by simp [keepNextNegative, renameClause]⟩
      have guardEq : relevantGuard (assignedBelow pivot) witness = negative pivot :=
        trimmedStepGuard pivot
      have sub : (relevantGuard (assignedBelow pivot) witness).Sublist (negative (n - 1)) := by
        rw [guardEq]
        exact (List.range_sublist.mpr (show pivot ≤ n - 1 by omega)).map (·, false)
      have hit := BoundedReplay.hit (assignedBelow pivot) (fun _ => pivot) replay
        available matchPremises (SatResolutionDag.GuardFamily.oneLine 0) (by simp) sub
        (by intro c hc; simpa [renameClause] using hc)
      refine ⟨_, hit, ?_, List.mem_cons_of_mem _ ?_⟩
      · simp [len, Nat.mul_succ]
      · simp [SatResolutionDag.translated, renameClause, guardEq, pivot]

theorem cacheRefutation (n : Nat) :
    ∃ lines, BoundedReplay (formula n) [] [[]] (negative (n - 1)) lines ∧
      lines.length = 2 * n ∧ [] ∈ lines ++ formula n := by
  obtain ⟨lines, run, len, last⟩ := cachePrefix n n (Nat.le_refl n)
  exact ⟨lines, run, len, by simpa [negative] using last⟩

private theorem rename_id (c : Clause) : renameClause id c = c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rcases l with ⟨v, b⟩
      simpa only [renameClause, List.map_cons, id_eq, List.cons.injEq, true_and] using ih

/-- A single hit with no assigned variables can instead put the cost into
    the number of cached proof bodies. -/
theorem singleHitRefutation (n : Nat) :
    ∃ parts lines, BoundedReplay (formula n) [] parts [] lines ∧
      parts.length = n ∧ [] ∈ lines ++ formula n := by
  obtain ⟨parts, ordinary, len, empty⟩ := ordinaryRefutation n
  obtain ⟨proof, _⟩ := ordinary.traceAndSupport
  let assigned : Nat → Bool := fun _ => false
  have guard : relevantGuard assigned (formula n) = [] := by
    simp [relevantGuard, assigned]
  have covers : ∀ d ∈ formula n, ∃ e ∈ formula n,
      e.filter (fun l => !assigned l.1) ⊆ renameClause id d := by
    intro d hd
    exact ⟨d, hd, by rw [rename_id]; exact List.filter_sublist.subset⟩
  have block := BoundedReplay.hit (base := formula n) (ordinary := [])
    (parts := parts) (footprint := []) (earlier := []) assigned id .nil
    (fun _ h => h) covers proof empty (by simp [guard])
    (by intro d hd; simpa [rename_id] using hd)
  exact ⟨parts, _, block, len, by simp [guard]⟩

#print axioms replayTradeoff
#print axioms excludesFixedBudgets
#print axioms allTrueResidual
#print axioms fixedHitFootprint
#print axioms pureExact
#print axioms cacheRefutation
#print axioms singleHitRefutation

end SatResolutionParameters
