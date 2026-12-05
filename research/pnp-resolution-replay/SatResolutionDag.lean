import SatResolutionCache

namespace SatResolutionDag

open SatResolutionCache (Literal Clause CNF renameClause restrict)

/-- A step uses two optional weakenings before resolution and one afterwards.
    Thus every step can be written with at most four ordinary inference lines. -/
inductive Step (available : CNF) : Clause → Prop
  | weaken {d c : Clause} : d ∈ available → d ⊆ c → Step available c
  | resolve {d e a b c : Clause} {v : Nat} :
      d ∈ available → e ∈ available →
      d ⊆ (v, true) :: a → e ⊆ (v, false) :: b →
      a ++ b ⊆ c → Step available c

/-- A DAG proof in reverse line order. Earlier conclusions remain available. -/
inductive Trace (base : CNF) : CNF → Prop
  | nil : Trace base []
  | add {lines : CNF} {c : Clause} :
      Trace base lines → Step (lines ++ base) c → Trace base (c :: lines)

theorem Step.mono {a b : CNF} {c : Clause} (step : Step a c) (h : a ⊆ b) :
    Step b c := by
  cases step with
  | weaken hd sub => exact .weaken (h hd) sub
  | resolve hd he sd se out => exact .resolve (h hd) (h he) sd se out

theorem Trace.append {base earlier later : CNF} (first : Trace base earlier)
    (second : Trace (earlier ++ base) later) :
    Trace base (later ++ earlier) := by
  induction second with
  | nil => exact first
  | add _ step ih =>
      exact .add ih (by simpa [List.append_assoc] using step)

def translated (r : Nat → Nat) (guard c : Clause) : Clause := renameClause r c ++ guard

private theorem translated_subset (r : Nat → Nat) (guard : Clause)
    {a b : Clause} (sub : a ⊆ b) : translated r guard a ⊆ translated r guard b := by
  intro l hl
  rcases List.mem_append.mp hl with hm | hg
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, sub hx, rfl⟩))
  · exact List.mem_append.mpr (.inr hg)

private theorem resolve_subset (r : Nat → Nat) (guard : Clause)
    {a b c : Clause} (out : a ++ b ⊆ c) :
    translated r guard a ++ translated r guard b ⊆ translated r guard c := by
  have left : a ⊆ c := fun _ h => out (List.mem_append.mpr (.inl h))
  have right : b ⊆ c := fun _ h => out (List.mem_append.mpr (.inr h))
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact translated_subset r guard left h
  · exact translated_subset r guard right h

private theorem translateStep {source available : CNF} {c : Clause}
    (r : Nat → Nat) (guard : Clause)
    (covers : ∀ d ∈ source, ∃ e ∈ available, e ⊆ translated r guard d)
    (step : Step source c) : Step available (translated r guard c) := by
  cases step with
  | weaken hd sub =>
      obtain ⟨e, he, covered⟩ := covers _ hd
      exact .weaken he (fun _ h => translated_subset r guard sub (covered h))
  | resolve hd he sd se out =>
      obtain ⟨d', hd', cd⟩ := covers _ hd
      obtain ⟨e', he', ce⟩ := covers _ he
      exact .resolve hd' he' (fun _ h => translated_subset r guard sd (cd h))
        (fun _ h => translated_subset r guard se (ce h)) (resolve_subset r guard out)

/-- Translate each line once. Every source premise is covered by an available
    clause, and every derived line can refer to its earlier translated premise. -/
theorem translateTrace {cached available lines : CNF}
    (r : Nat → Nat) (guard : Clause)
    (covers : ∀ d ∈ cached, ∃ e ∈ available, e ⊆ translated r guard d)
    (proof : Trace cached lines) : Trace available (lines.map (translated r guard)) := by
  induction proof with
  | nil => exact .nil
  | @add lines c _ step ih =>
      apply Trace.add ih
      apply translateStep r guard _ step
      intro d hd
      rcases List.mem_append.mp hd with hline | hbase
      · exact ⟨translated r guard d,
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d, hline, rfl⟩)), fun _ h => h⟩
      · obtain ⟨e, he, sub⟩ := covers d hbase
        exact ⟨e, List.mem_append.mpr (.inr he), sub⟩

/-- Even a refutation whose empty clause is an input exposes the guard in one
    additional step, so subsequent hits can refer to it as an ordinary line. -/
theorem cacheBlock {cached available lines : CNF}
    (r : Nat → Nat) (guard : Clause)
    (covers : ∀ d ∈ cached, ∃ e ∈ available, e ⊆ translated r guard d)
    (proof : Trace cached lines) (empty : [] ∈ lines ++ cached) :
    Trace available (guard :: lines.map (translated r guard)) := by
  apply Trace.add (translateTrace r guard covers proof)
  rcases List.mem_append.mp empty with hin | hin
  · apply Step.weaken _ (fun _ h => h)
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨[], hin, rfl⟩))
  · obtain ⟨e, he, sub⟩ := covers [] hin
    exact .weaken (List.mem_append.mpr (.inr he)) sub

private theorem restrictionCovers {available cached : CNF}
    (assigned value : Nat → Bool) (r : Nat → Nat) (guard : Clause)
    (containsFalse : ∀ l : Literal, assigned l.1 = true →
      value l.1 ≠ l.2 → l ∈ guard)
    (covers : ∀ d ∈ cached,
      ∃ e ∈ restrict assigned value available, e ⊆ renameClause r d) :
    ∀ d ∈ cached, ∃ e ∈ available, e ⊆ translated r guard d := by
  intro d hd
  obtain ⟨e, he, sub⟩ := covers d hd
  obtain ⟨f, hf, restored⟩ :=
    SatResolutionCache.restrict_covered available assigned value guard containsFalse he
  refine ⟨f, hf, ?_⟩
  intro l hl
  rcases List.mem_append.mp (restored hl) with h | h
  · exact List.mem_append.mpr (.inl (sub h))
  · exact List.mem_append.mpr (.inr h)

/-- The visible trace can use earlier learned guards as inputs to later hits.
    Each hit carries a local DAG refutation of its cached CNF. The cost counts
    each ordinary step once and each cache hit by its local DAG length plus one. -/
inductive CacheRun (base : CNF) : Nat → CNF → Prop
  | nil : CacheRun base 0 []
  | ordinary {cost : Nat} {visible : CNF} {c : Clause} :
      CacheRun base cost visible → Step (visible ++ base) c →
      CacheRun base (cost + 1) (c :: visible)
  | hit {cost : Nat} {visible cached lines : CNF} {guard : Clause}
      (assigned value : Nat → Bool) (r : Nat → Nat) :
      CacheRun base cost visible →
      (∀ l : Literal, assigned l.1 = true → value l.1 ≠ l.2 → l ∈ guard) →
      (∀ d ∈ cached, ∃ e ∈ restrict assigned value (visible ++ base),
        e ⊆ renameClause r d) →
      Trace cached lines → [] ∈ lines ++ cached →
      CacheRun base (cost + (lines.length + 1)) (guard :: visible)

/-- A global additive bound. No earlier proof is copied merely because a
    later cache certificate cites a guard that proof derived. -/
theorem compile {base visible : CNF} {cost : Nat} (run : CacheRun base cost visible) :
    ∃ lines, Trace base lines ∧ lines.length = cost ∧
      visible ++ base ⊆ lines ++ base := by
  induction run with
  | nil => exact ⟨[], .nil, rfl, fun _ h => h⟩
  | ordinary _ step ih =>
      obtain ⟨lines, proof, len, contains⟩ := ih
      refine ⟨_ :: lines, .add proof (step.mono contains), by simp [len], ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (contains hc)
  | hit assigned value r _ guardComplete matchProof certificate empty ih =>
      obtain ⟨earlier, proof, len, contains⟩ := ih
      have covered := restrictionCovers assigned value r _ guardComplete matchProof
      have block := cacheBlock r _ (fun d hd => by
        obtain ⟨e, he, sub⟩ := covered d hd
        exact ⟨e, contains he, sub⟩) certificate empty
      refine ⟨_, proof.append block, by simp [len]; omega, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        change c ∈ (_ ++ earlier) ++ base
        rw [List.append_assoc]
        exact List.mem_append.mpr (.inr (contains hc))

theorem compileRefutation {base visible : CNF} {cost : Nat}
    (run : CacheRun base cost visible) (empty : [] ∈ visible ++ base) :
    ∃ lines, Trace base lines ∧ lines.length = cost ∧ [] ∈ lines ++ base := by
  obtain ⟨lines, proof, len, contains⟩ := compile run
  exact ⟨lines, proof, len, contains empty⟩

/-- Keep only the first introduction of a clause in chronological order.
    Later references can use that introduction with the same premises. -/
theorem Trace.removeDuplicates {base lines : CNF} (proof : Trace base lines) :
    ∃ unique, Trace base unique ∧ unique.Nodup ∧ unique ⊆ lines ∧
      lines ++ base ⊆ unique ++ base := by
  induction proof with
  | nil => exact ⟨[], .nil, .nil, fun _ h => h, fun _ h => h⟩
  | @add lines c _ step ih =>
      obtain ⟨unique, trace, nodup, sub, covers⟩ := ih
      by_cases seen : c ∈ unique ++ base
      · refine ⟨unique, trace, nodup, ?_, ?_⟩
        · intro d hd
          exact List.mem_cons_of_mem _ (sub hd)
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact seen
          · exact covers hd
      · refine ⟨c :: unique, .add trace (step.mono covers),
          List.nodup_cons.mpr ⟨fun h => seen (List.mem_append.mpr (.inl h)), nodup⟩,
          ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (sub hd)
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (covers hd)

/-- A list covering all candidate conclusions bounds the number of shared
    lines, even when the raw translation repeats a conclusion many times. -/
theorem Trace.boundBySupport {base lines support : CNF}
    (proof : Trace base lines) (supported : lines ⊆ support) :
    ∃ shared, Trace base shared ∧ shared.length ≤ support.length ∧
      lines ++ base ⊆ shared ++ base := by
  obtain ⟨shared, trace, nodup, sub, covers⟩ := proof.removeDuplicates
  exact ⟨shared, trace, nodup.length_le_of_subset (fun _ h => supported (sub h)), covers⟩

/-- An earlier stronger clause can replace a later weaker one. The invariant
    keeps a subsuming representative for every original premise. -/
theorem Trace.removeSubsumed {base lines : CNF} (proof : Trace base lines) :
    ∃ shared, Trace base shared ∧ shared.Sublist lines ∧
      ∀ d ∈ lines ++ base, ∃ e ∈ shared ++ base, e ⊆ d := by
  induction proof with
  | nil => exact ⟨[], .nil, .slnil, fun d hd => ⟨d, hd, fun _ h => h⟩⟩
  | @add lines c _ step ih =>
      obtain ⟨shared, trace, sublist, covers⟩ := ih
      by_cases seen : ∃ e ∈ shared ++ base, e ⊆ c
      · refine ⟨shared, trace, sublist.cons c, ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact seen
        · exact covers d hd
      · have step' : Step (shared ++ base) c := by
          cases step with
          | weaken hd sub =>
              obtain ⟨e, he, stronger⟩ := covers _ hd
              exact .weaken he (fun _ h => sub (stronger h))
          | resolve hd he sd se out =>
              obtain ⟨d', hd', strongD⟩ := covers _ hd
              obtain ⟨e', he', strongE⟩ := covers _ he
              exact .resolve hd' he' (fun _ h => sd (strongD h))
                (fun _ h => se (strongE h)) out
        refine ⟨c :: shared, .add trace step', sublist.cons_cons c, ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
        · obtain ⟨e, he, sub⟩ := covers d hd
          exact ⟨e, List.mem_cons_of_mem _ he, sub⟩

theorem Trace.removeSubsumedRefutation {base lines : CNF} (proof : Trace base lines)
    (empty : [] ∈ lines ++ base) :
    ∃ shared, Trace base shared ∧ shared.Sublist lines ∧ [] ∈ shared ++ base := by
  obtain ⟨shared, trace, sublist, covers⟩ := proof.removeSubsumed
  obtain ⟨e, he, sub⟩ := covers [] empty
  have eq : e = [] := by
    cases e with
    | nil => rfl
    | cons h t => exact False.elim (by simpa using sub (List.mem_cons_self (a := h) (l := t)))
  exact ⟨shared, trace, sublist, eq ▸ he⟩

inductive PlainStep (available : CNF) : Clause → Prop
  | weaken {c d : Clause} : d ∈ available → d ⊆ c → PlainStep available c
  | resolve {a b : Clause} {v : Nat} :
      (v, true) :: a ∈ available → (v, false) :: b ∈ available →
      PlainStep available (a ++ b)

inductive PlainTrace (base : CNF) : CNF → Prop
  | nil : PlainTrace base []
  | add {lines : CNF} {c : Clause} :
      PlainTrace base lines → PlainStep (lines ++ base) c → PlainTrace base (c :: lines)

theorem Trace.toPlain {base lines : CNF} (proof : Trace base lines) :
    ∃ plain, PlainTrace base plain ∧ plain.length ≤ 4 * lines.length ∧
      lines ++ base ⊆ plain ++ base := by
  induction proof with
  | nil => exact ⟨[], .nil, by simp, fun _ h => h⟩
  | @add lines c _ step ih =>
      obtain ⟨plain, trace, len, covers⟩ := ih
      have retain : ∀ {tail : CNF}, plain ++ base ⊆ tail ++ (plain ++ base) :=
        fun h => List.mem_append.mpr (.inr h)
      cases step with
      | weaken hd sub =>
          refine ⟨c :: plain, .add trace (.weaken (covers hd) sub), ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (covers hd)
      | @resolve d e a b c v hd he sd se out =>
          have first := PlainTrace.add trace (PlainStep.weaken (covers hd) sd)
          have second := PlainTrace.add first
            (PlainStep.weaken (List.mem_cons_of_mem ((v, true) :: a) (covers he)) se)
          have third := PlainTrace.add second (PlainStep.resolve
            (List.mem_cons_of_mem ((v, false) :: b) List.mem_cons_self)
            List.mem_cons_self)
          have fourth := PlainTrace.add third (PlainStep.weaken List.mem_cons_self out)
          refine ⟨_, fourth, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (retain (tail := [a ++ b, (v, false) :: b,
                (v, true) :: a]) (covers hx))

theorem compilePlainRefutation {base visible : CNF} {cost : Nat}
    (run : CacheRun base cost visible) (empty : [] ∈ visible ++ base) :
    ∃ plain, PlainTrace base plain ∧ plain.length ≤ 4 * cost ∧ [] ∈ plain ++ base := by
  obtain ⟨lines, proof, len, hasEmpty⟩ := compileRefutation run empty
  obtain ⟨plain, trace, bound, covers⟩ := proof.toPlain
  exact ⟨plain, trace, len ▸ bound, covers hasEmpty⟩

namespace GuardFamily

def guard {n : Nat} (bits : Fin n → Bool) : Clause :=
  List.ofFn fun i : Fin n => (i.val, !bits i)

theorem subset_iff {n : Nat} (a b : Fin n → Bool) :
    guard a ⊆ guard b ↔ a = b := by
  constructor
  · intro sub
    funext i
    have ha : (i.val, !a i) ∈ guard a := List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (sub ha)
    have eq : j = i := Fin.ext (congrArg Prod.fst hj)
    subst j
    have hb := congrArg Prod.snd hj
    cases aa : a i <;> cases bb : b i <;> simp_all
  · rintro rfl
    exact fun _ h => h

def assignments : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (assignments n).map (fun f => Fin.cases false f) ++
        (assignments n).map (fun f => Fin.cases true f)

theorem assignments_length (n : Nat) : (assignments n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [assignments, ih, Nat.pow_succ, Nat.mul_two]

theorem assignments_nodup (n : Nat) : (assignments n).Nodup := by
  induction n with
  | zero => simp [assignments]
  | succ n ih =>
      have extendNodup (b : Bool) :
          ((assignments n).map (fun f (i : Fin (n + 1)) => (Fin.cases b f i : Bool))).Nodup := by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        apply (List.nodup_iff_pairwise_ne.mp ih).imp
        intro a c ne eq
        apply ne
        funext i
        simpa using congrFun eq i.succ
      rw [assignments, List.nodup_append]
      refine ⟨extendNodup false, extendNodup true, ?_⟩
      intro a ha b hb eq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      have zero := congrFun eq 0
      simp at zero

def conflict (n : Nat) : CNF := [[(n, true)], [(n, false)]]

theorem oneLine (n : Nat) : Trace (conflict n) [[]] := by
  refine .add .nil (.resolve (a := []) (b := []) (v := n)
    ?_ ?_ (fun _ h => h) (fun _ h => h) (fun _ h => h))
  · simp [conflict]
  · simp [conflict]

def isAssigned (n x : Nat) : Bool := decide (x < n)
def assignment {n : Nat} (bits : Fin n → Bool) (x : Nat) : Bool :=
  if h : x < n then bits ⟨x, h⟩ else false

theorem containsFalse {n : Nat} (bits : Fin n → Bool) (l : Literal)
    (assigned : isAssigned n l.1 = true) (wrong : assignment bits l.1 ≠ l.2) :
    l ∈ guard bits := by
  rcases l with ⟨x, b⟩
  have hx : x < n := of_decide_eq_true assigned
  refine List.mem_ofFn.mpr ⟨⟨x, hx⟩, ?_⟩
  simp only [assignment, dif_pos hx] at wrong
  cases h : bits ⟨x, hx⟩ <;> cases b <;> simp_all

private theorem coversConflict {n : Nat} (bits : Fin n → Bool) (visible : CNF)
    (d : Clause) (hd : d ∈ conflict n) :
    ∃ e ∈ restrict (isAssigned n) (assignment bits) (visible ++ conflict n),
      e ⊆ renameClause id d := by
  have input (b : Bool) (member : [(n, b)] ∈ conflict n) :
      [(n, b)] ∈ restrict (isAssigned n) (assignment bits) (visible ++ conflict n) := by
    refine List.mem_map.mpr ⟨[(n,b)], List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact List.mem_append.mpr (.inr member)
    · simp [isAssigned]
    · simp [isAssigned]
  rcases (show d = [(n, true)] ∨ d = [(n, false)] from by
    simpa [conflict] using hd) with rfl | rfl
  · exact ⟨_, input true (by simp [conflict]), by simp [renameClause]⟩
  · exact ⟨_, input false (by simp [conflict]), by simp [renameClause]⟩

theorem replay {n : Nat} (inputs : List (Fin n → Bool)) :
    CacheRun (conflict n) (2 * inputs.length) (inputs.map guard) := by
  induction inputs with
  | nil => exact .nil
  | cons bits rest ih =>
      have hit := CacheRun.hit (isAssigned n) (assignment bits) id ih
        (containsFalse bits) (coversConflict bits _) (oneLine n) (by simp)
      simpa [Nat.mul_succ] using hit

/-- One fixed one-line cached certificate can generate exponentially many
    distinct, pairwise non-subsuming guards. The original CNF itself already
    has a one-line refutation, so this is a bound on trace outputs only. -/
theorem exponentialGuards (n : Nat) :
    ∃ guards : CNF, guards.length = 2 ^ n ∧
      guards.Pairwise (fun a b => ¬ a ⊆ b) ∧
      CacheRun (conflict n) (2 * 2 ^ n) guards := by
  refine ⟨(assignments n).map guard, by simp [assignments_length], ?_, ?_⟩
  · rw [List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (assignments_nodup n)).imp
    intro a b ne sub
    exact ne ((subset_iff a b).mp sub)
  · simpa [assignments_length] using replay (assignments n)

end GuardFamily

#print axioms GuardFamily.exponentialGuards
#print axioms compilePlainRefutation
#print axioms Trace.boundBySupport
#print axioms Trace.removeSubsumedRefutation

#print axioms compileRefutation

end SatResolutionDag
