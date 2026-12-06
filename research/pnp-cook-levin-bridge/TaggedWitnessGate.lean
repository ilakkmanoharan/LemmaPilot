import WitnessGate

namespace LemmaPilot.CookLevin.TaggedWitnessGate
open Turing Function PvsNP.Prog PvsNP.Emb
open PvsNP.D3OH (SK SΓ st update_st_c update_st_out)
open UnaryHorner WitnessGate BitstringEncoding

abbrev Stack := Option (SK Counter)
abbrev Γ : Stack → Type
  | none => TaggedRecoder.Symbol
  | some k => SΓ Counter k

abbrev Label (cs : List ℕ) := Bool ⊕ UnaryHorner.Label cs
abbrev leftLabel {cs : List ℕ} : Label cs := .inl false
abbrev rightLabel {cs : List ℕ} : Label cs := .inl true
abbrev source : Stack := none
abbrev buffer : Stack := some .out
abbrev argument : Stack := some (.c .argument)
abbrev witness : Stack := some (.c .witness)

def embed : SEmb (SΓ Counter) Γ where
  e := some
  inj := fun _ _ h => Option.some.inj h
  ι := fun _ => Equiv.refl _

def inputBit : Option TaggedRecoder.Symbol → Bool
  | some (.inl b) | some (.inr (some b)) => b
  | _ => false

def isLeft : Option TaggedRecoder.Symbol → Bool
  | some (.inl _) => true
  | _ => false

def start (cs : List ℕ) : Label cs :=
  .inr (entry ⟨cs, by simp [List.mem_tails]⟩)

def program (cs : List ℕ) : Label cs → TM2.Stmt Γ (Label cs) Bool
  | .inl false => .pop source (fun _ => isLeft)
      (.branch id
        (.pop source (fun _ => inputBit)
          (.pop source (fun b _ => b)
            (.push argument (fun _ => ())
              (pushList buffer [true, true, true]
                (.push buffer id (pushList buffer [true, false] (.goto fun _ => leftLabel)))))))
        (.push buffer (fun _ => false) (.goto fun _ => rightLabel)))
  | .inl true => .peek source (fun _ s => s.isSome)
      (.branch id
        (.pop source (fun _ => inputBit)
          (.push witness (fun _ => ())
            (.push buffer (fun _ => true)
              (.push buffer id (.push buffer (fun _ => false) (.goto fun _ => rightLabel))))))
        (.goto fun _ => start cs))
  | .inr l => mapS embed Sum.inr (gateProgram cs l)

def contents (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    ∀ k, List (Γ k)
  | none => src
  | some k => st F buf k

def cfg {cs : List ℕ} (l : Label cs) (flag : Bool)
    (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) : TM2.Cfg Γ (Label cs) Bool :=
  ⟨some l, flag, contents src F buf⟩

@[simp] theorem updateSource (src src' : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    update (contents src F buf) source src' = contents src' F buf := by
  funext k
  cases k <;> simp [contents, Function.update]

@[simp] theorem updateCounter (src : List TaggedRecoder.Symbol) (F : Counter → ℕ)
    (buf : List Bool) (c : Counter) (n : ℕ) :
    update (contents src F buf) (some (.c c)) (cnt () n) = contents src (update F c n) buf := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = .c c
    · subst k
      simp [contents]
    · rw [update_of_ne (by simpa using h)]
      have e := congrFun (update_st_c F buf c n) k
      rw [update_of_ne h] at e
      exact e

@[simp] theorem updateBuffer (src : List TaggedRecoder.Symbol) (F : Counter → ℕ)
    (buf buf' : List Bool) :
    update (contents src F buf) buffer buf' = contents src F buf' := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = .out
    · subst k
      simp [contents]
    · rw [update_of_ne (by simpa using h)]
      have e := congrFun (update_st_out F buf buf') k
      rw [update_of_ne h] at e
      exact e

@[simp] theorem atSource (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    contents src F buf source = src := rfl
@[simp] theorem atCounter (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) (c : Counter) :
    contents src F buf (some (.c c)) = cnt () (F c) := rfl
@[simp] theorem atBuffer (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    contents src F buf buffer = buf := rfl

def leftSymbols : List Bool → List TaggedRecoder.Symbol
  | [] => []
  | b :: bs => .inl true :: .inl b :: .inl false :: leftSymbols bs

def rightSymbols (w : List Bool) : List TaggedRecoder.Symbol :=
  w.map (fun b => .inr (some b))

theorem leftSymbols_eq (x : List Bool) : leftSymbols x = (bitEncode x).map Sum.inl := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change Sum.inl true :: Sum.inl b :: Sum.inl false :: leftSymbols bs =
      Sum.inl true :: Sum.inl b :: Sum.inl false :: (bitEncode bs).map Sum.inl
    rw [ih]

private theorem leftStep (cs : List ℕ) (b flag : Bool)
    (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    TM2.step (program cs)
      (cfg leftLabel flag (.inl true :: .inl b :: .inl false :: src) F buf) =
      some (cfg leftLabel b src (update F .argument (F .argument + 1))
        (false :: true :: b :: true :: true :: true :: buf)) := by
  simp [cfg, TM2.step, program, TM2.stepAux, isLeft, inputBit, pushList, ← cnt_succ, argument]
  rw [updateCounter, updateBuffer]

private theorem separatorStep (cs : List ℕ) (flag : Bool)
    (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    TM2.step (program cs) (cfg leftLabel flag (.inr none :: src) F buf) =
      some (cfg rightLabel false src F (false :: buf)) := by
  simp [cfg, TM2.step, program, TM2.stepAux, isLeft]

private theorem rightStep (cs : List ℕ) (b flag : Bool)
    (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    TM2.step (program cs) (cfg rightLabel flag (.inr (some b) :: src) F buf) =
      some (cfg rightLabel b src (update F .witness (F .witness + 1))
        (false :: b :: true :: buf)) := by
  simp [cfg, TM2.step, program, TM2.stepAux, inputBit, ← cnt_succ, witness]
  rw [updateCounter, updateBuffer]

private theorem endStep (cs : List ℕ) (flag : Bool)
    (F : Counter → ℕ) (buf : List Bool) :
    TM2.step (program cs) (cfg rightLabel flag [] F buf) =
      some (cfg (start cs) false [] F buf) := by
  simp [cfg, TM2.step, program, TM2.stepAux]

private theorem countTwice (F : Counter → ℕ) (c : Counter) (n : ℕ) :
    update (update F c (F c + 1)) c (F c + 1 + n) = update F c (F c + (n + 1)) := by
  rw [update_idem]
  congr 1
  omega

theorem readLeft (cs : List ℕ) (x : List Bool) (flag : Bool)
    (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf : List Bool) :
    Run (program cs) (x.length + 1)
      (cfg leftLabel flag (leftSymbols x ++ .inr none :: src) F buf)
      (cfg rightLabel false src (update F .argument (F .argument + x.length))
        (false :: (leftSymbols x |>.flatMap pairSymbol).reverse ++ buf)) := by
  induction x generalizing flag F buf with
  | nil =>
    simpa [leftSymbols] using (Run.head (separatorStep cs flag src F buf)
      (Run.zero (M := program cs) _))
  | cons b bs ih =>
    have r := Run.head (leftStep cs b flag (leftSymbols bs ++ .inr none :: src) F buf)
      (ih b (update F .argument (F .argument + 1))
        (false :: true :: b :: true :: true :: true :: buf))
    simpa [leftSymbols, pairSymbol, List.flatMap_cons, List.reverse_cons, List.append_assoc,
      countTwice, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using r

theorem readRight (cs : List ℕ) (w : List Bool) (flag : Bool)
    (F : Counter → ℕ) (buf : List Bool) :
    Run (program cs) (w.length + 1)
      (cfg rightLabel flag (rightSymbols w) F buf)
      (cfg (start cs) false [] (update F .witness (F .witness + w.length))
        ((rightSymbols w |>.flatMap pairSymbol).reverse ++ buf)) := by
  induction w generalizing flag F buf with
  | nil =>
    simpa [rightSymbols] using (Run.head (endStep cs flag F buf)
      (Run.zero (M := program cs) _))
  | cons b bs ih =>
    have r := Run.head (rightStep cs b flag (rightSymbols bs) F buf)
      (ih b (update F .witness (F .witness + 1)) (false :: b :: true :: buf))
    simpa [rightSymbols, pairSymbol, List.flatMap_cons, List.reverse_cons, List.append_assoc,
      countTwice, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using r

def counters (x w : List Bool) : Counter → ℕ
  | .argument => x.length
  | .witness => w.length
  | _ => 0

theorem loadTagged (cs : List ℕ) (x w : List Bool) :
    Run (program cs) (x.length + 1 + (w.length + 1))
      (cfg leftLabel false (taggedPair x w) (fun _ => 0) [])
      (cfg (start cs) false [] (counters x w) (bitEncode (x, w)).reverse) := by
  rw [← verifierInputRecode x w]
  have htag : taggedPair x w = leftSymbols x ++ .inr none :: rightSymbols w := by
    simp only [taggedPair, leftSymbols_eq, rightSymbols, List.append_assoc, List.singleton_append]
  rw [htag]
  have r := readLeft cs x false (rightSymbols w) (fun _ => 0) []
  have s := readRight cs w false (update (fun _ => 0) .argument (0 + x.length))
    (false :: (leftSymbols x |>.flatMap pairSymbol).reverse ++ [])
  have same : update (update (fun _ => 0) Counter.argument (0 + x.length)) Counter.witness
          (update (fun _ => 0) Counter.argument (0 + x.length) Counter.witness + w.length)
      = counters x w := by
    funext c
    cases c <;> simp [counters]
  rw [same] at s
  simpa [List.flatMap_append, List.flatMap_cons, pairSymbol, List.reverse_append, List.reverse_cons,
    List.append_assoc] using r.trans s

private theorem embedsGate (cs : List ℕ) :
    Embeds embed (Sum.inr : UnaryHorner.Label cs → Label cs) (gateProgram cs) (program cs) :=
  fun _ => Or.inl rfl

/-- One finite labelled program loads the actual tagged input, retains its recoded
bits, evaluates the witness polynomial and reaches the appropriate dispatch label. -/
theorem taggedGate (p : Polynomial ℕ) :
    ∃ (cs : List ℕ) (time : Polynomial ℕ), ∀ (x w : List Bool),
      ∃ F flag, CounterBound F (update (counters x w) .accumulator (p.eval x.length)) ∧
        RunLe (program cs)
        (x.length + 1 + (w.length + 1) + (time.eval x.length + (2 * w.length + 1)))
        (cfg leftLabel false (taggedPair x w) (fun _ => 0) [])
        (cfg (.inr (decisionLabel cs (decide (w.length ≤ p.eval x.length))))
          flag [] F (bitEncode (x, w)).reverse) := by
  obtain ⟨cs, time, gate⟩ := boundedGate p
  refine ⟨cs, time, fun x w => ?_⟩
  let buf := (bitEncode (x, w)).reverse
  obtain ⟨F, flag, hF, r⟩ := gate (counters x w) rfl rfl rfl rfl false buf
  have hA : Agree embed (st (counters x w) buf) (contents [] (counters x w) buf) := by
    intro k
    change st (counters x w) buf k = (st (counters x w) buf k).map id
    rw [List.map_id]
  obtain ⟨S', step, finalAgree, frame⟩ := runLe_embed Sum.inr (embedsGate cs) r hA
  have hS : S' = contents [] F buf := by
    funext k
    cases k with
    | none =>
      exact frame none (fun _ h => by cases h)
    | some k =>
      have h := finalAgree k
      change S' (some k) = (st F buf k).map id at h
      simpa [contents] using h
  rw [hS] at step
  exact ⟨F, flag, hF, ((loadTagged cs x w).le le_rfl).trans step⟩

abbrev DispatchLabel (cs : List ℕ) := Bool ⊕ Label cs

def sameStacks : SEmb Γ Γ where
  e := id
  inj := fun _ _ h => h
  ι := fun _ => Equiv.refl _

/-- Two distinct entry labels for the continuation. Only the true label is the
verifier entry. The false label is reserved for rejection. -/
noncomputable def dispatch (cs : List ℕ)
    (handler : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool) :
    DispatchLabel cs → TM2.Stmt Γ (DispatchLabel cs) Bool
  | .inl answer => handler answer
  | .inr l => by
    classical
    exact if l = .inr (decisionLabel cs false) then .goto (fun _ => .inl false)
      else if l = .inr (decisionLabel cs true) then .goto (fun _ => .inl true)
      else mapS sameStacks Sum.inr (program cs l)

private theorem distinctDecisions (cs : List ℕ) :
    decisionLabel cs true ≠ decisionLabel cs false := by
  intro h
  have eq := congrArg Prod.snd h
  change Phase.move = Phase.add at eq
  cases eq

private theorem dispatchEmbeds (cs : List ℕ)
    (cont : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool) :
    Embeds sameStacks (Sum.inr : Label cs → DispatchLabel cs) (program cs) (dispatch cs cont) := by
  classical
  intro l
  by_cases h0 : l = .inr (decisionLabel cs false)
  · right
    simp [h0, program, mapS]
  · by_cases h1 : l = .inr (decisionLabel cs true)
    · right
      simp [h1, program, mapS]
    · exact Or.inl (by simp [dispatch, h0, h1])

private theorem dispatchStep (cs : List ℕ)
    (cont : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool)
    (answer flag : Bool) (S : ∀ k, List (Γ k)) :
    TM2.step (dispatch cs cont) ⟨some (.inr (.inr (decisionLabel cs answer))), flag, S⟩ =
      some ⟨some (.inl answer), flag, S⟩ := by
  cases answer <;> simp [TM2.step, dispatch, distinctDecisions, TM2.stepAux]

private theorem sameStacksAgree (S : ∀ k, List (Γ k)) : Agree sameStacks S S := by
  intro k
  change S k = (S k).map id
  rw [List.map_id]

/-- The original witness bound selects the handler before either handler runs.
The duration, counters and reversed payload at dispatch are independent of handler code. -/
theorem dispatchGate (p : Polynomial ℕ) :
    ∃ (cs : List ℕ) (time : Polynomial ℕ), ∀ (x w : List Bool),
      ∃ ticks F flag, CounterBound F (update (counters x w) .accumulator (p.eval x.length)) ∧
        ticks ≤ x.length + 1 + (w.length + 1) + (time.eval x.length + (2 * w.length + 1)) + 1 ∧
        ∀ handler : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool,
          Run (dispatch cs handler) ticks
            ⟨some (.inr leftLabel), false, contents (taggedPair x w) (fun _ => 0) []⟩
            ⟨some (.inl (decide (w.length ≤ p.eval x.length))), flag,
              contents [] F (bitEncode (x, w)).reverse⟩ := by
  obtain ⟨cs, time, gate⟩ := taggedGate p
  refine ⟨cs, time, fun x w => ?_⟩
  obtain ⟨F, flag, hF, ticks, cost, r⟩ := gate x w
  refine ⟨ticks + 1, F, flag, hF, Nat.add_le_add_right cost 1, fun handler => ?_⟩
  obtain ⟨S', run, agrees, _⟩ := run_embed Sum.inr (dispatchEmbeds cs handler)
    ticks _ _ _ _ _ _ _ r (sameStacksAgree _)
  have equal : S' = contents [] F (bitEncode (x, w)).reverse := by
    funext k
    have h := agrees k
    change S' k = (contents [] F (bitEncode (x, w)).reverse k).map id at h
    simpa using h
  rw [equal] at run
  exact run.trans (Run.head (dispatchStep cs handler _ _ _) (Run.zero _))

theorem taggedLength (x w : List Bool) :
    (taggedPair x w).length = 3 * x.length + 1 + w.length := by
  have leftLength (a : List Bool) : (bitEncode a).length = 3 * a.length := by
    induction a with
    | nil => rfl
    | cons b bs ih =>
      change (true :: b :: false :: bitEncode bs).length = _
      simp [ih]
      omega
  simp [taggedPair, leftLength]
  omega

noncomputable def machine (cs : List ℕ)
    (handler : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool) : FinTM2 where
  K := Stack
  k₀ := source
  k₁ := buffer
  Γ := Γ
  Λ := DispatchLabel cs
  main := .inr leftLabel
  σ := Bool
  initialState := false
  m := dispatch cs handler

private theorem initial (cs : List ℕ) (handler : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool)
    (src : List TaggedRecoder.Symbol) :
    initList (machine cs handler) src =
      ⟨some (.inr leftLabel), false, contents src (fun _ => 0) []⟩ := by
  simp only [initList, machine]
  congr 1
  funext k
  rcases k with _ | (_ | c) <;> rfl

/-- The dispatch bound is a polynomial in the actual tagged input length. The
result stops at the chosen handler's entry, with the exact payload reversed. -/
theorem dispatchWithinPolynomial (p : Polynomial ℕ) :
    ∃ (cs : List ℕ) (budget : Polynomial ℕ),
      ∀ (handler : Bool → TM2.Stmt Γ (DispatchLabel cs) Bool) (x w : List Bool),
        ∃ F flag, CounterBound F (update (counters x w) .accumulator (p.eval x.length)) ∧
          RunLe (machine cs handler).m (budget.eval (taggedPair x w).length)
            (initList (machine cs handler) (taggedPair x w))
            ⟨some (.inl (decide (w.length ≤ p.eval x.length))), flag,
              contents [] F (bitEncode (x, w)).reverse⟩ := by
  obtain ⟨cs, time, gate⟩ := dispatchGate p
  refine ⟨cs, time + 3 * Polynomial.X + 4, fun handler x w => ?_⟩
  obtain ⟨ticks, F, flag, hF, cost, r⟩ := gate x w
  rw [initial]
  refine ⟨F, flag, hF, (r handler).le (cost.trans ?_)⟩
  have len := taggedLength x w
  have hmono := Polynomial.eval_mono_nat time (show x.length ≤ (taggedPair x w).length by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

/-- Use an immediate halt as the rejected branch, reserving the other branch
for the supplied verifier entry. The rejected run still has scratch data. -/
def rejectingHandler {cs : List ℕ} (verifierEntry : TM2.Stmt Γ (DispatchLabel cs) Bool) :
    Bool → TM2.Stmt Γ (DispatchLabel cs) Bool
  | false => .halt
  | true => verifierEntry

theorem overlongHalts (p : Polynomial ℕ) :
    ∃ (cs : List ℕ) (budget : Polynomial ℕ),
      ∀ (verifierEntry : TM2.Stmt Γ (DispatchLabel cs) Bool) (x w : List Bool),
        p.eval x.length < w.length →
        ∃ F flag,
          RunLe (machine cs (rejectingHandler verifierEntry)).m
            (budget.eval (taggedPair x w).length)
            (initList (machine cs (rejectingHandler verifierEntry)) (taggedPair x w))
            ⟨none, flag, contents [] F (bitEncode (x, w)).reverse⟩ := by
  obtain ⟨cs, budget, gate⟩ := dispatchWithinPolynomial p
  refine ⟨cs, budget + 1, fun verifierEntry x w hw => ?_⟩
  let handler := rejectingHandler verifierEntry
  obtain ⟨F, flag, _, r⟩ := gate handler x w
  rw [decide_eq_false (Nat.not_le_of_gt hw)] at r
  have haltStep : TM2.step (machine cs handler).m
      ⟨some (.inl false), flag, contents [] F (bitEncode (x, w)).reverse⟩ =
      some ⟨none, flag, contents [] F (bitEncode (x, w)).reverse⟩ := rfl
  exact ⟨F, flag, by simpa using r.trans ((Run.head haltStep (Run.zero _)).le (le_refl 1))⟩

end LemmaPilot.CookLevin.TaggedWitnessGate

#print axioms LemmaPilot.CookLevin.TaggedWitnessGate.loadTagged
#print axioms LemmaPilot.CookLevin.TaggedWitnessGate.taggedGate
#print axioms LemmaPilot.CookLevin.TaggedWitnessGate.dispatchGate
#print axioms LemmaPilot.CookLevin.TaggedWitnessGate.dispatchWithinPolynomial
#print axioms LemmaPilot.CookLevin.TaggedWitnessGate.overlongHalts
