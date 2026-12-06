import SatResolutionDag

namespace SatResolutionSlice

open SatResolutionCache (Literal Clause CNF renameClause restrict)
open SatResolutionDag (Trace Step translated)

private theorem Step.dependencies {available : CNF} {c : Clause}
    (step : Step available c) :
    ∃ needed : CNF, needed.length ≤ 2 ∧ needed ⊆ available ∧
      ∀ f : CNF, needed ⊆ f → Step f c := by
  cases step with
  | @weaken d c hd sub =>
      refine ⟨[d], by simp, ?_, fun f has => .weaken (has (by simp)) sub⟩
      intro x hx
      have eq : x = d := by simpa using hx
      simpa [eq] using hd
  | @resolve d e a b c v hd he sd se out =>
      refine ⟨[d, e], by simp, ?_,
        fun f has => .resolve (has (by simp)) (has (by simp)) sd se out⟩
      intro x hx
      rcases (show x = d ∨ x = e from by simpa using hx) with rfl | rfl
      · exact hd
      · exact he

/-- Walk the certificate backwards from the requested conclusions. Skip an
    inference whenever its conclusion need not be supplied at that point. -/
theorem slice {base lines targets : CNF} (proof : Trace base lines)
    (available : targets ⊆ lines ++ base) :
    ∃ inputs kept : CNF, inputs ⊆ base ∧ kept.Sublist lines ∧
      Trace inputs kept ∧ targets ⊆ kept ++ inputs := by
  induction proof generalizing targets with
  | nil => exact ⟨targets, [], available, .slnil, .nil, fun _ h => h⟩
  | @add lines c _ step ih =>
      by_cases earlier : targets ⊆ lines ++ base
      · obtain ⟨inputs, kept, used, sub, trace, contains⟩ := ih earlier
        exact ⟨inputs, kept, used, sub.cons c, trace, contains⟩
      · obtain ⟨needed, _, prior, rebuild⟩ := Step.dependencies step
        let pending := targets.filter (· != c)
        have previous : needed ++ pending ⊆ lines ++ base := by
          intro d hd
          rcases List.mem_append.mp hd with mem | mem
          · exact prior mem
          · obtain ⟨wanted, different⟩ := List.mem_filter.mp mem
            rcases List.mem_cons.mp (available wanted) with rfl | old
            · simp at different
            · exact old
        obtain ⟨inputs, kept, used, sub, trace, contains⟩ := ih previous
        have neededKept : needed ⊆ kept ++ inputs :=
          fun _ h => contains (List.mem_append.mpr (.inl h))
        refine ⟨inputs, c :: kept, used, sub.cons_cons c,
          .add trace (rebuild _ neededKept), ?_⟩
        intro d hd
        by_cases eq : d = c
        · subst d
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (contains (List.mem_append.mpr
            (.inr (List.mem_filter.mpr ⟨hd, by simp [eq]⟩))))

theorem sliceRefutation {base lines : CNF} (proof : Trace base lines)
    (empty : [] ∈ lines ++ base) :
    ∃ inputs kept : CNF, inputs ⊆ base ∧ kept.Sublist lines ∧
      Trace inputs kept ∧ [] ∈ kept ++ inputs := by
  have available : ([[]] : CNF) ⊆ lines ++ base := by
    intro d hd
    have eq : d = [] := by simpa using hd
    simpa [eq] using empty
  obtain ⟨inputs, kept, used, sub, trace, contains⟩ := slice proof available
  exact ⟨inputs, kept, used, sub, trace, contains (by simp)⟩

/-- The guard retains exactly the assigned literal occurrences in the chosen
    original clauses. The clauses must survive the restriction. -/
def relevantGuard (assigned : Nat → Bool) (witnesses : CNF) : Clause :=
  witnesses.flatten.filter fun l => assigned l.1

private theorem filterCover {assigned : Nat → Bool} {witnesses : CNF}
    {e d : Clause} (member : e ∈ witnesses)
    (sub : e.filter (fun l => !assigned l.1) ⊆ d) :
    e ⊆ d ++ relevantGuard assigned witnesses := by
  intro l hl
  cases eq : assigned l.1
  · exact List.mem_append.mpr (.inl (sub (List.mem_filter.mpr ⟨hl, by simp [eq]⟩)))
  · exact List.mem_append.mpr (.inr (List.mem_filter.mpr
      ⟨List.mem_flatten.mpr ⟨e, member, hl⟩, eq⟩))

theorem relevantGuard_false (assigned value : Nat → Bool) (witnesses : CNF)
    (survives : ∀ e ∈ witnesses,
      e.any (fun l => assigned l.1 && (value l.1 == l.2)) = false)
    {l : Literal} (mem : l ∈ relevantGuard assigned witnesses) :
    assigned l.1 = true ∧ value l.1 ≠ l.2 := by
  obtain ⟨allMem, fixed⟩ := List.mem_filter.mp mem
  obtain ⟨e, he, hl⟩ := List.mem_flatten.mp allMem
  refine ⟨fixed, ?_⟩
  intro eq
  have hit : e.any (fun t => assigned t.1 && (value t.1 == t.2)) = true :=
    List.any_eq_true.mpr ⟨l, hl, by simp [fixed, eq]⟩
  have live := survives e he
  rw [hit] at live
  contradiction

/-- Replaying a cached certificate only requires the assigned literals
    removed from the chosen premise matches. The guard can be strictly
    smaller than the clause negating the whole partial assignment. -/
theorem replayRelevant {cached available witnesses lines : CNF}
    (assigned : Nat → Bool) (r : Nat → Nat)
    (inScope : witnesses ⊆ available)
    (matchesClauses : ∀ d ∈ cached, ∃ e ∈ witnesses,
      e.filter (fun l => !assigned l.1) ⊆ renameClause r d)
    (proof : Trace cached lines) (empty : [] ∈ lines ++ cached) :
    Trace available
      (relevantGuard assigned witnesses :: lines.map (translated r (relevantGuard assigned witnesses))) := by
  apply SatResolutionDag.cacheBlock r _ _ proof empty
  intro d hd
  obtain ⟨e, he, sub⟩ := matchesClauses d hd
  exact ⟨e, inScope he, filterCover he sub⟩

/-- Slice the cached derivation before selecting the original clauses whose
    assigned literals will be restored. Witnesses for discarded inputs contribute
    no guard literals and discarded inferences generate no translated lines. -/
theorem replaySliced {cached available lines : CNF}
    (assigned : Nat → Bool) (r : Nat → Nat) (witness : Clause → Clause)
    (usable : ∀ d ∈ cached, witness d ∈ available ∧
      (witness d).filter (fun l => !assigned l.1) ⊆ renameClause r d)
    (proof : Trace cached lines) (empty : [] ∈ lines ++ cached) :
    ∃ inputs kept : CNF, inputs ⊆ cached ∧ kept.Sublist lines ∧
      Trace inputs kept ∧ [] ∈ kept ++ inputs ∧
      let g := relevantGuard assigned (inputs.map witness)
      Trace available (g :: kept.map (translated r g)) := by
  obtain ⟨inputs, kept, sub, subseq, trace, hasEmpty⟩ := sliceRefutation proof empty
  refine ⟨inputs, kept, sub, subseq, trace, hasEmpty, ?_⟩
  apply replayRelevant assigned r _ _ trace hasEmpty
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact (usable d (sub hd)).1
  · intro d hd
    exact ⟨witness d, List.mem_map.mpr ⟨d, hd, rfl⟩, (usable d (sub hd)).2⟩

/-- A match using no assigned variables yields an unconditional refutation,
    even when the search made many assignments before finding the hit. -/
theorem unassignedWitnesses {cached available witnesses lines : CNF}
    (assigned : Nat → Bool) (r : Nat → Nat)
    (inScope : witnesses ⊆ available)
    (matchesClauses : ∀ d ∈ cached, ∃ e ∈ witnesses,
      e.filter (fun l => !assigned l.1) ⊆ renameClause r d)
    (noFixed : ∀ l ∈ witnesses.flatten, assigned l.1 = false)
    (proof : Trace cached lines) (empty : [] ∈ lines ++ cached) :
    Trace available ([] :: lines.map (translated r [])) := by
  have cleared : relevantGuard assigned witnesses = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have ⟨mem, fixed⟩ := List.mem_filter.mp hl
    simp [noFixed l mem] at fixed
  simpa only [cleared] using replayRelevant assigned r inScope matchesClauses proof empty

/-- Enumerate positional sublists. Repeated literals can produce duplicates. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (x :: ·)

theorem sublists_length {α : Type} (xs : List α) :
    (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sublists, ih, Nat.pow_succ, Nat.mul_two]

theorem sublist_mem {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    xs ∈ sublists ys := by
  induction h with
  | slnil => simp [sublists]
  | cons x _ ih => exact List.mem_append.mpr (.inl ih)
  | cons_cons x _ ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

/-- Every translated line lies in this pool if its unguarded, renamed part
    lies in parts and its guard is a sublist of footprint. -/
def linePool (parts : CNF) (footprint : Clause) : CNF :=
  (sublists footprint).flatMap fun g => parts.map (· ++ g)

theorem linePool_length (parts : CNF) (footprint : Clause) :
    (linePool parts footprint).length = parts.length * 2 ^ footprint.length := by
  have count (guards : CNF) :
      (guards.flatMap fun g => parts.map (· ++ g)).length = parts.length * guards.length := by
    induction guards with
    | nil => simp
    | cons g gs ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  exact (count _).trans (by rw [sublists_length])

theorem linePool_mem {parts : CNF} {footprint g p : Clause}
    (body : p ∈ parts) (guard : g.Sublist footprint) : p ++ g ∈ linePool parts footprint :=
  List.mem_flatMap.mpr ⟨g, sublist_mem guard, List.mem_map.mpr ⟨p, body, rfl⟩⟩

/-- Chronological replay with an input-independent budget for the ordinary
    conclusions and a shared pool of renamed bodies and guard literals.
    The available clauses can include conclusions from earlier cache blocks. -/
inductive BoundedReplay (base ordinary parts : CNF) (footprint : Clause) : CNF → Prop
  | nil : BoundedReplay base ordinary parts footprint []
  | ordinaryStep {earlier : CNF} {c : Clause} :
      BoundedReplay base ordinary parts footprint earlier →
      Step (earlier ++ base) c → c ∈ ordinary →
      BoundedReplay base ordinary parts footprint (c :: earlier)
  | hit {earlier cached witnesses localLines : CNF} (assigned : Nat → Bool) (r : Nat → Nat) :
      BoundedReplay base ordinary parts footprint earlier →
      witnesses ⊆ earlier ++ base →
      (∀ d ∈ cached, ∃ e ∈ witnesses,
        e.filter (fun l => !assigned l.1) ⊆ renameClause r d) →
      Trace cached localLines → [] ∈ localLines ++ cached →
      (relevantGuard assigned witnesses).Sublist footprint →
      (∀ c ∈ localLines, renameClause r c ∈ parts) →
      BoundedReplay base ordinary parts footprint
        ((relevantGuard assigned witnesses ::
          localLines.map (translated r (relevantGuard assigned witnesses))) ++ earlier)

theorem BoundedReplay.traceAndSupport {base ordinary parts lines : CNF} {footprint : Clause}
    (run : BoundedReplay base ordinary parts footprint lines) :
    Trace base lines ∧ lines ⊆ ordinary ++ linePool ([] :: parts) footprint := by
  induction run with
  | nil => exact ⟨.nil, by simp⟩
  | ordinaryStep _ step member ih =>
      refine ⟨.add ih.1 step, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_append.mpr (.inl member)
      · exact ih.2 hc
  | hit assigned r _ inScope matchesClauses proof empty guard bodies ih =>
      refine ⟨ih.1.append (replayRelevant assigned r inScope matchesClauses proof empty), ?_⟩
      intro c hc
      rcases List.mem_append.mp hc with localMem | priorMem
      · apply List.mem_append.mpr
        right
        rcases List.mem_cons.mp localMem with rfl | hc
        · exact linePool_mem (p := []) List.mem_cons_self guard
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
          exact linePool_mem (List.mem_cons_of_mem [] (bodies d hd)) guard
      · exact ih.2 priorMem

/-- The shared proof budget depends on relevant footprint and renamed bodies,
    even if a search repeats exponentially many full-assignment guards. -/
theorem boundedReplay_refutation {base ordinary parts lines : CNF} {footprint : Clause}
    (run : BoundedReplay base ordinary parts footprint lines) (empty : [] ∈ lines ++ base) :
    ∃ shared, Trace base shared ∧ [] ∈ shared ++ base ∧
      shared.length ≤ ordinary.length + (parts.length + 1) * 2 ^ footprint.length := by
  obtain ⟨trace, supported⟩ := run.traceAndSupport
  obtain ⟨shared, proof, bound, covers⟩ := trace.boundBySupport supported
  exact ⟨shared, proof, covers empty, by simpa [linePool_length] using bound⟩

/-- Clauses are read as sets of literals. The resolvent removes every
    occurrence of the selected pivot from each parent. -/
def resolvent (v : Nat) (p q : Clause) : Clause :=
  p.filter (· != (v, true)) ++ q.filter (· != (v, false))

inductive PureTrace (base : CNF) : CNF → Prop
  | nil : PureTrace base []
  | resolve {prior : CNF} {p q : Clause} {v : Nat} :
      PureTrace base prior → p ∈ prior ++ base → q ∈ prior ++ base →
      (v, true) ∈ p → (v, false) ∈ q →
      PureTrace base (resolvent v p q :: prior)

private theorem pivotAbsent {p a : Clause} {l : Literal}
    (covered : p ⊆ l :: a) (absent : l ∉ p) : p ⊆ a := by
  intro x hx
  rcases List.mem_cons.mp (covered hx) with rfl | rest
  · exact False.elim (absent hx)
  · exact rest

private theorem stripPivot {p a : Clause} {l : Literal} (covered : p ⊆ l :: a) :
    p.filter (· != l) ⊆ a := by
  intro x hx
  obtain ⟨hp, different⟩ := List.mem_filter.mp hx
  rcases List.mem_cons.mp (covered hp) with rfl | rest
  · simp at different
  · exact rest

/-- Weakening and subsuming premises add no power for refutation size.
    Each retained line is a subclause of the original conclusion. -/
theorem removeWeakening {base lines : CNF} (proof : Trace base lines) :
    ∃ pure, PureTrace base pure ∧ pure.length ≤ lines.length ∧
      ∀ d ∈ lines ++ base, ∃ e ∈ pure ++ base, e ⊆ d := by
  induction proof with
  | nil => exact ⟨[], .nil, by simp, fun d hd => ⟨d, hd, fun _ h => h⟩⟩
  | @add lines c _ step ih =>
      obtain ⟨pure, trace, len, represents⟩ := ih
      have keep (e : Clause) (mem : e ∈ pure ++ base) (sub : e ⊆ c) :
          ∃ later, PureTrace base later ∧ later.length ≤ (c :: lines).length ∧
            ∀ d ∈ (c :: lines) ++ base, ∃ f ∈ later ++ base, f ⊆ d := by
        refine ⟨pure, trace, by simp only [List.length_cons]; omega, ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨e, mem, sub⟩
        · exact represents d hd
      cases step with
      | weaken hd sub =>
          obtain ⟨p, hp, covered⟩ := represents _ hd
          exact keep p hp (fun _ h => sub (covered h))
      | @resolve d e a b c v hd he da eb out =>
          obtain ⟨p, hp, pSub⟩ := represents _ hd
          obtain ⟨q, hq, qSub⟩ := represents _ he
          have left : p ⊆ (v, true) :: a := fun _ h => da (pSub h)
          have right : q ⊆ (v, false) :: b := fun _ h => eb (qSub h)
          by_cases hPos : (v, true) ∈ p
          · by_cases hNeg : (v, false) ∈ q
            · refine ⟨resolvent v p q :: pure, .resolve trace hp hq hPos hNeg,
                by simpa only [List.length_cons] using Nat.succ_le_succ len, ?_⟩
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · refine ⟨_, List.mem_cons_self, ?_⟩
                intro l hl
                rcases List.mem_append.mp hl with hl | hl
                · exact out (List.mem_append.mpr (.inl (stripPivot left hl)))
                · exact out (List.mem_append.mpr (.inr (stripPivot right hl)))
              · obtain ⟨u, hu, sub⟩ := represents t ht
                exact ⟨u, List.mem_cons_of_mem _ hu, sub⟩
            · exact keep q hq (fun _ h => out (List.mem_append.mpr (.inr (pivotAbsent right hNeg h))))
          · exact keep p hp (fun _ h => out (List.mem_append.mpr (.inl (pivotAbsent left hPos h))))

theorem removeWeakeningRefutation {base lines : CNF} (proof : Trace base lines)
    (empty : [] ∈ lines ++ base) :
    ∃ pure, PureTrace base pure ∧ pure.length ≤ lines.length ∧ [] ∈ pure ++ base := by
  obtain ⟨pure, trace, len, covers⟩ := removeWeakening proof
  obtain ⟨e, he, sub⟩ := covers [] empty
  have eq : e = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ h => by simpa using sub h
  exact ⟨pure, trace, len, by simpa [eq] using he⟩

theorem boundedReplayPure {base ordinary parts lines : CNF} {footprint : Clause}
    (run : BoundedReplay base ordinary parts footprint lines) (empty : [] ∈ lines ++ base) :
    ∃ pure, PureTrace base pure ∧ [] ∈ pure ++ base ∧
      pure.length ≤ ordinary.length + (parts.length + 1) * 2 ^ footprint.length := by
  obtain ⟨kept, proof, hasEmpty, bound⟩ := boundedReplay_refutation run empty
  obtain ⟨pure, trace, len, emptyPure⟩ := removeWeakeningRefutation proof hasEmpty
  exact ⟨pure, trace, emptyPure, Nat.le_trans len bound⟩

/-- Any lower bound for pure resolution applies directly to this replay
    budget. An external lower bound can be supplied for a particular family. -/
theorem lowerBoundTransfers {base ordinary parts lines : CNF} {footprint : Clause}
    (run : BoundedReplay base ordinary parts footprint lines) (empty : [] ∈ lines ++ base)
    {lower : Nat}
    (minimal : ∀ pure, PureTrace base pure → [] ∈ pure ++ base → lower ≤ pure.length) :
    lower ≤ ordinary.length + (parts.length + 1) * 2 ^ footprint.length := by
  obtain ⟨pure, proof, emptyPure, budget⟩ := boundedReplayPure run empty
  exact Nat.le_trans (minimal pure proof emptyPure) budget

/-- All replay guards in the earlier padding family can use the same empty
    relevant guard, and one pure resolution line proves the contradiction. -/
theorem paddedHitsCollapse (n : Nat) :
    relevantGuard (SatResolutionDag.GuardFamily.isAssigned n)
      (SatResolutionDag.GuardFamily.conflict n) = [] ∧
    PureTrace (SatResolutionDag.GuardFamily.conflict n) [[]] := by
  constructor
  · simp [relevantGuard, SatResolutionDag.GuardFamily.conflict,
      SatResolutionDag.GuardFamily.isAssigned]
  · have single : PureTrace (SatResolutionDag.GuardFamily.conflict n)
        [resolvent n [(n, true)] [(n, false)]] := by
      apply PureTrace.resolve (v := n) (p := [(n, true)]) (q := [(n, false)]) .nil <;>
        simp [SatResolutionDag.GuardFamily.conflict]
    simpa [resolvent] using single

#print axioms replaySliced
#print axioms sliceRefutation
#print axioms unassignedWitnesses
#print axioms boundedReplayPure
#print axioms lowerBoundTransfers
#print axioms paddedHitsCollapse

end SatResolutionSlice
