import GateCommand

namespace LemmaPilot.CookLevin.CommandVerifier

open Turing Function BitstringEncoding ComplexityTheory Millennium
open ComplexityTheory.PSubsetNP (ReachesIn)

section Machine

variable (M : FinTM2)

abbrev Label := Option M.Λ
abbrev State := M.σ × Bool
abbrev Stmt := TM2.Stmt M.Γ (Label M) (State M)

/-- Existing verifier steps act only on their own part of the state. -/
def lift : TM2.Stmt M.Γ M.Λ M.σ → Stmt M
  | .push k f q => .push k (fun s => f s.1) (lift q)
  | .peek k f q => .peek k (fun s o => (f s.1 o, s.2)) (lift q)
  | .pop k f q => .pop k (fun s o => (f s.1 o, s.2)) (lift q)
  | .load f q => .load (fun s => (f s.1, s.2)) (lift q)
  | .branch f q r => .branch (fun s => f s.1) (lift q) (lift r)
  | .goto f => .goto (fun s => some (f s.1))
  | .halt => .halt

variable (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

/-- A true tag calls the verifier on the remaining word. A false tag returns the
next bit immediately, without executing an original verifier statement. -/
def program : Label M → Stmt M
  | some l => lift M (M.m l)
  | none =>
    .pop M.k₀ (fun s o => (s.1, (o.map ei).getD false))
      (.branch Prod.snd
        (.load (fun s => (s.1, false)) (.goto fun _ => some M.main))
        (.pop M.k₀ (fun s o => (s.1, (o.map ei).getD false))
          (.push M.k₁ (fun s => eo.symm s.2) (.load (fun s => (s.1, false)) .halt))))

noncomputable def machine : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K
    k₀ := M.k₀
    k₁ := M.k₁
    Γ := M.Γ
    Λ := Label M
    main := none
    σ := State M
    initialState := (M.initialState, false)
    Γk₀Fin := M.Γk₀Fin
    m := program M ei eo }

def liftCfg (c : M.Cfg) : (machine M ei eo).Cfg :=
  ⟨c.l.map some, (c.var, false), c.stk⟩

private theorem liftStepAux (q : TM2.Stmt M.Γ M.Λ M.σ) (s : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lift M q) (s, false) S = liftCfg M ei eo (TM2.stepAux q s S) := by
  induction q generalizing s S with
  | push k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr => cases h : f s <;> simp [TM2.stepAux, lift, h, ihq, ihr, cond_true, cond_false] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem liftStep (c : M.Cfg) :
    (machine M ei eo).step (liftCfg M ei eo c) = (M.step c).map (liftCfg M ei eo) := by
  rcases c with ⟨_ | l, s, S⟩
  · rfl
  · exact congrArg some (liftStepAux M ei eo (M.m l) s S)

private theorem liftIterate (n : ℕ) (c : M.Cfg) :
    (flip bind (machine M ei eo).step)^[n] (some (liftCfg M ei eo c)) =
      ((flip bind M.step)^[n] (some c)).map (liftCfg M ei eo) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (flip bind M.step)^[n] (some c) with
    | none => rfl
    | some d => exact liftStep M ei eo d

private def initialStacks (word : List (M.Γ M.k₀)) : ∀ k, List (M.Γ k) :=
  (initList M word).stk

private theorem initialStacksEq (word : List (M.Γ M.k₀)) :
    initialStacks M word = update (fun _ => []) M.k₀ word := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initialStacks, initList]
  · simp [initialStacks, initList, h]

private theorem prefixedStep (word : List Bool) :
    (machine M ei eo).step
      (initList (machine M ei eo) ((true :: word).map ei.symm)) =
      some (liftCfg M ei eo (initList M (word.map ei.symm))) := by
  change TM2.step (program M ei eo)
      ⟨some none, (M.initialState, false), initialStacks M ((true :: word).map ei.symm)⟩ = _
  rw [initialStacksEq]
  simp only [TM2.step, program, TM2.stepAux, List.map_cons, update_self,
    List.head?_cons, Option.map_some, Equiv.apply_symm_apply, Option.getD_some, cond_true,
    List.tail_cons, update_idem]
  congr 2
  exact (initialStacksEq M (word.map ei.symm)).symm

private theorem finalStacksEq (word : List (M.Γ M.k₁)) :
    (haltList M word).stk = update (fun _ => []) M.k₁ word := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

private theorem constantStep (answer : Bool) :
    (machine M ei eo).step
      (initList (machine M ei eo) ([false, answer].map ei.symm)) =
      some (haltList (machine M ei eo) [eo.symm answer]) := by
  change TM2.step (program M ei eo)
      ⟨some none, (M.initialState, false), initialStacks M ([false, answer].map ei.symm)⟩ =
      some ⟨none, (M.initialState, false), (haltList M [eo.symm answer]).stk⟩
  rw [initialStacksEq, finalStacksEq]
  simp [TM2.step, program, TM2.stepAux, update_idem]

private theorem liftHalt (word : List (M.Γ M.k₁)) :
    liftCfg M ei eo (haltList M word) = haltList (machine M ei eo) word := rfl

theorem runAccepted (word : List Bool) (answer : Bool) (n : ℕ)
    (h : ReachesIn M.step (initList M (word.map ei.symm)) (haltList M [eo.symm answer]) n) :
    ReachesIn (machine M ei eo).step
      (initList (machine M ei eo) ((true :: word).map ei.symm))
      (haltList (machine M ei eo) [eo.symm answer]) (1 + n) := by
  have h' : ReachesIn (machine M ei eo).step
      (liftCfg M ei eo (initList M (word.map ei.symm)))
      (haltList (machine M ei eo) [eo.symm answer]) n := by
    obtain ⟨k, hk, hRun⟩ := h
    exact ⟨k, hk, by rw [liftIterate, hRun, Option.map_some, liftHalt]; rfl⟩
  exact (ReachesIn.single (prefixedStep M ei eo word)).trans h'

theorem runConstant (answer : Bool) :
    ReachesIn (machine M ei eo).step
      (initList (machine M ei eo) ([false, answer].map ei.symm))
      (haltList (machine M ei eo) [eo.symm answer]) 1 :=
  ReachesIn.single (constantStep M ei eo answer)

end Machine

abbrev Pair := List Bool × List Bool

def requestEncoding (p : Polynomial ℕ) (emptyAnswer : Bool) (pair : Pair) : List Bool :=
  GateCommand.encode (GateCommand.select emptyAnswer p pair.1 pair.2) (bitEncode pair)

noncomputable def requestMachine (p : Polynomial ℕ) (emptyAnswer : Bool) :
    TM2ComputableInPolyTime (fun pair : Pair => taggedPair pair.1 pair.2)
      (requestEncoding p emptyAnswer) id where
  toTM2ComputableAux := (GateCommand.commandMachine p emptyAnswer).toTM2ComputableAux
  time := (GateCommand.commandMachine p emptyAnswer).time
  outputsFun pair := (GateCommand.commandMachine p emptyAnswer).outputsFun pair

def execute (p : Polynomial ℕ) (emptyAnswer : Bool) (R : Pair → Bool) (pair : Pair) : Bool :=
  match GateCommand.select emptyAnswer p pair.1 pair.2 with
  | .check => R pair
  | .answer b => b

theorem executeBounded (p : Polynomial ℕ) (L : DecisionProblem) (R : Pair → Bool) :
    execute p (L []) R = boundedVerifier L p R := by
  funext pair
  rcases pair with ⟨x, w⟩
  cases x with
  | nil => rfl
  | cons b bs =>
    by_cases hw : w.length ≤ p.eval (bs.length + 1) <;>
      simp [execute, GateCommand.select, boundedVerifier, hw]

/-- A command is either forwarded intact to the original verifier or answered
in one transition. The output is the model's canonical singleton Boolean. -/
noncomputable def executeMachine (p : Polynomial ℕ) (emptyAnswer : Bool) {R : Pair → Bool}
    (h : TM2ComputableInPolyTime bitEncode bitEncode R) :
    TM2ComputableInPolyTime (requestEncoding p emptyAnswer) bitEncode (execute p emptyAnswer R) where
  tm := machine h.tm h.inputAlphabet h.outputAlphabet
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := 1 + h.time
  outputsFun pair := by
    apply ReachesIn.toEvalsToInTime
    change ReachesIn (machine h.tm h.inputAlphabet h.outputAlphabet).step
      (initList (machine h.tm h.inputAlphabet h.outputAlphabet)
        ((requestEncoding p emptyAnswer pair).map h.inputAlphabet.symm))
      (haltList (machine h.tm h.inputAlphabet h.outputAlphabet)
        [h.outputAlphabet.symm (execute p emptyAnswer R pair)])
      ((1 + h.time).eval (requestEncoding p emptyAnswer pair).length)
    cases eq : GateCommand.select emptyAnswer p pair.1 pair.2 with
    | check =>
      simp only [requestEncoding, execute, eq, GateCommand.encode]
      obtain ⟨⟨k, hr⟩, hk⟩ := h.outputsFun pair
      have base : ReachesIn h.tm.step
          (initList h.tm ((bitEncode pair).map h.inputAlphabet.symm))
          (haltList h.tm [h.outputAlphabet.symm (R pair)])
          (h.time.eval (bitEncode pair).length) := ⟨k, hk, hr⟩
      refine (runAccepted h.tm h.inputAlphabet h.outputAlphabet _ _ _ base).mono ?_
      simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
      exact Nat.add_le_add_left (Polynomial.eval_mono_nat h.time (Nat.le_succ _)) 1
    | answer b =>
      simp only [requestEncoding, execute, eq, GateCommand.encode]
      refine (runConstant h.tm h.inputAlphabet h.outputAlphabet b).mono ?_
      simp [Polynomial.eval_add]

/-- End-to-end guarded verifier in the actual tagged tableau input encoding. -/
theorem guardedTableauVerifier (L : DecisionProblem) (p : Polynomial ℕ) {R : Pair → Bool}
    (h : IsPolyTime R) :
    PolynomialTimeCheckingRelation canonicalInput (fin_encoding_string Bool)
      (fun x w => boundedVerifier L p R (x, w) = true) := by
  obtain ⟨verifier⟩ := h
  obtain ⟨compiled⟩ := PvsNP.tm2ComputableInPolyTime_comp
    (requestMachine p (L [])) (executeMachine p (L []) verifier)
  have tagEq (x w : List Bool) :
      taggedPair x w = (pair_encoding canonicalInput (fin_encoding_string Bool)).encode (x, w) := by
    simp only [taggedPair, canonicalInput, fin_encoding_string, pair_encoding.encode_eq,
      List.append_assoc, List.singleton_append, id_eq]
    rfl
  have tagEqFn :
      (fun pair : Pair => taggedPair pair.1 pair.2) =
        (pair_encoding canonicalInput (fin_encoding_string Bool)).encode :=
    funext (fun ⟨x, w⟩ => tagEq x w)
  rw [tagEqFn] at compiled
  simp only [comp_id, executeBounded] at compiled
  exact ⟨boundedVerifier L p R, compiled, fun _ => Iff.rfl⟩

theorem verifierTransport : VerifierTransport := by
  intro L hL
  obtain ⟨p, R, hR, spec⟩ := hL
  obtain ⟨k, hk⟩ := boundedVerifierLanguage spec
  exact ⟨Bool, inferInstance, fun x w => boundedVerifier L p R (x, w) = true, k,
    guardedTableauVerifier L p hR, hk⟩

theorem equalityFromGuardedTableau (output : DenseToThree) (decider : ThreeSAT ∈ P) :
    P = NP :=
  equalityFromTableau verifierTransport output decider

end LemmaPilot.CookLevin.CommandVerifier

#print axioms LemmaPilot.CookLevin.CommandVerifier.guardedTableauVerifier
#print axioms LemmaPilot.CookLevin.CommandVerifier.verifierTransport
#print axioms LemmaPilot.CookLevin.CommandVerifier.equalityFromGuardedTableau
