import TaggedWitnessGate

namespace LemmaPilot.CookLevin.GateCommand
set_option backward.isDefEq.respectTransparency false

open Turing Function PvsNP.Prog PvsNP.Emb BitstringEncoding
open PvsNP.D3OH (SK SΓ st)
open UnaryHorner WitnessGate
open TaggedWitnessGate (taggedLength counters DispatchLabel)

inductive Command
  | check
  | answer (b : Bool)
  deriving DecidableEq, Fintype

def select (emptyAnswer : Bool) (p : Polynomial ℕ) (x w : List Bool) : Command :=
  if x.isEmpty then .answer (w.isEmpty && emptyAnswer)
  else if w.length ≤ p.eval x.length then .check else .answer false

def encode (cmd : Command) (payload : List Bool) : List Bool :=
  match cmd with
  | .check => true :: payload
  | .answer b => [false, b]

abbrev Stack := Option TaggedWitnessGate.Stack
abbrev Γ : Stack → Type
  | none => Bool
  | some k => TaggedWitnessGate.Γ k

abbrev source : Stack := some TaggedWitnessGate.source
abbrev buffer : Stack := some TaggedWitnessGate.buffer
abbrev output : Stack := none
abbrev count (c : Counter) : Stack := some (some (.c c))

abbrev Label (cs : List ℕ) := (Command × Bool) ⊕ DispatchLabel cs
abbrev cleaning {cs : List ℕ} (cmd : Command) : Label cs := .inl (cmd, false)
abbrev sending {cs : List ℕ} (cmd : Command) : Label cs := .inl (cmd, true)
abbrev Stmt (cs : List ℕ) := TM2.Stmt Γ (Label cs) Bool

def embed : SEmb TaggedWitnessGate.Γ Γ :=
  ⟨some, fun _ _ h => Option.some.inj h, fun _ => Equiv.refl _⟩

/-- Each round removes a symbol from every nonempty counter. -/
def popCounters {cs : List ℕ} (k : Stmt cs) : Stmt cs :=
  .pop (count .argument) (fun s o => s || o.isSome)
    (.pop (count .witness) (fun s o => s || o.isSome)
      (.pop (count .accumulator) (fun s o => s || o.isSome)
        (.pop (count .index) (fun s o => s || o.isSome)
          (.pop (count .product) (fun s o => s || o.isSome)
            (.pop (count .temporary) (fun s o => s || o.isSome) k)))))

def cleaningCode {cs : List ℕ} (cmd : Command) : Stmt cs :=
  .load (fun _ => false) (popCounters
    (.branch id (.goto fun _ => cleaning cmd) (.goto fun _ => sending cmd)))

def finish {cs : List ℕ} (prefixBits : List Bool) : Stmt cs :=
  pushList output prefixBits.reverse (.load (fun _ => false) .halt)

def sendingCode {cs : List ℕ} (cmd : Command) : Stmt cs :=
  .peek buffer (fun _ b => b.isNone)
    (.branch id
      (match cmd with | .check => finish [true] | .answer b => finish [false, b])
      (match cmd with
        | .check => .pop buffer (fun _ b => b.getD false)
            (.push output id (.goto fun _ => sending cmd))
        | .answer _ => .pop buffer (fun _ _ => false) (.goto fun _ => sending cmd)))

def choose {cs : List ℕ} (emptyAnswer inBound : Bool) : Stmt cs :=
  .peek (count .argument) (fun _ o => o.isNone)
    (.branch id
      (.pop buffer (fun _ _ => false)
        (.peek buffer (fun _ o => o.isNone)
          (.goto fun s => cleaning (.answer (s && emptyAnswer)))))
      (.goto fun _ => cleaning (if inBound then .check else .answer false)))

noncomputable def program (cs : List ℕ) (emptyAnswer : Bool) : Label cs → Stmt cs
  | .inl (cmd, false) => cleaningCode cmd
  | .inl (cmd, true) => sendingCode cmd
  | .inr (.inl b) => choose emptyAnswer b
  | .inr (.inr l) =>
    mapS embed Sum.inr (TaggedWitnessGate.dispatch cs (fun _ => .halt) (.inr l))

def contents (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf out : List Bool) :
    ∀ k, List (Γ k)
  | none => out
  | some k => TaggedWitnessGate.contents src F buf k

def cfg {cs : List ℕ} (l : Option (Label cs)) (flag : Bool) (src : List TaggedRecoder.Symbol)
    (F : Counter → ℕ) (buf out : List Bool) : TM2.Cfg Γ (Label cs) Bool :=
  ⟨l, flag, contents src F buf out⟩

@[simp] theorem atOutput (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf out : List Bool) :
    contents src F buf out output = out := rfl
@[simp] theorem atCounter (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf out : List Bool)
    (c : Counter) : contents src F buf out (count c) = cnt () (F c) := rfl
@[simp] theorem atBuffer (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf out : List Bool) :
    contents src F buf out buffer = buf := rfl

@[simp] theorem updateCount (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf out : List Bool)
    (c : Counter) (n : ℕ) :
    update (contents src F buf out) (count c) (cnt () n) = contents src (update F c n) buf out := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = some (.c c)
    · subst k; simp [contents, count]
    · rw [update_of_ne (by simpa using h)]
      have e := congrFun (TaggedWitnessGate.updateCounter src F buf c n) k
      rw [update_of_ne h] at e
      exact e

@[simp] theorem updateBuffer (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf buf' out : List Bool) :
    update (contents src F buf out) buffer buf' = contents src F buf' out := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = TaggedWitnessGate.buffer
    · subst k; simp [contents, buffer]
    · rw [update_of_ne (by simpa using h)]
      have e := congrFun (TaggedWitnessGate.updateBuffer src F buf buf') k
      rw [update_of_ne h] at e
      exact e

@[simp] theorem updateOutput (src : List TaggedRecoder.Symbol) (F : Counter → ℕ) (buf out out' : List Bool) :
    update (contents src F buf out) output out' = contents src F buf out' := by
  funext k
  cases k <;> simp [contents, output, Function.update]

def counterSum (F : Counter → ℕ) : ℕ :=
  F .argument + F .witness + F .accumulator + F .index + F .product + F .temporary

private theorem counterSumZero (F : Counter → ℕ) (h : counterSum F = 0) : F = fun _ => 0 := by
  unfold counterSum at h
  funext c
  cases c <;> omega

def lowered (F : Counter → ℕ) : Counter → ℕ := fun c => F c - 1

private theorem loweredLt (F : Counter → ℕ) (h : counterSum F ≠ 0) :
    counterSum (lowered F) < counterSum F := by
  unfold counterSum lowered at *
  omega

private theorem loweredZero : lowered (fun _ => 0) = fun _ => 0 := rfl

@[simp] private theorem tailCnt (n : ℕ) : (cnt () n).tail = cnt () (n - 1) := by
  cases n <;> rfl

@[simp] private theorem headCnt (n : ℕ) : (cnt () n).head?.isSome = decide (n ≠ 0) := by
  cases n <;> rfl

private theorem lowerUpdates (F : Counter → ℕ) :
    update (update (update (update (update (update F
      .argument (F .argument - 1)) .witness (F .witness - 1))
      .accumulator (F .accumulator - 1)) .index (F .index - 1))
      .product (F .product - 1)) .temporary (F .temporary - 1) = lowered F := by
  funext c
  cases c <;> simp [lowered]

private theorem cleaningStep (cs : List ℕ) (emptyAnswer : Bool) (cmd : Command) (flag : Bool)
    (F : Counter → ℕ) (buf : List Bool) :
    TM2.step (program cs emptyAnswer) (cfg (some (cleaning cmd)) flag [] F buf []) =
      some (if counterSum F = 0 then cfg (some (sending cmd)) false [] (fun _ => 0) buf []
      else cfg (some (cleaning cmd)) true [] (lowered F) buf []) := by
  have b :
      (decide (F .argument ≠ 0) || decide (F .witness ≠ 0) ||
       decide (F .accumulator ≠ 0) || decide (F .index ≠ 0) ||
       decide (F .product ≠ 0) || decide (F .temporary ≠ 0)) =
      decide (counterSum F ≠ 0) := by
    simp only [Bool.or_eq_decide, decide_eq_true_eq, decide_eq_decide, counterSum]
    omega
  simp only [TM2.step, program, cleaningCode, popCounters, cfg, TM2.stepAux, atCounter,
    headCnt, tailCnt, Bool.false_or, id_eq]
  repeat' (rw [updateCount]; simp only [atCounter, headCnt, tailCnt])
  simp only [update_apply, reduceCtorEq, if_false]

  rw [b]
  by_cases h : counterSum F = 0
  · have eq := counterSumZero F h
    simp only [h, if_pos, ne_self_iff_false, decide_false, cond_false]
    rw [updateCount, lowerUpdates, eq, loweredZero]
  · simp only [if_neg h, decide_eq_true h, cond_true]
    rw [updateCount, lowerUpdates]

theorem clearRun (cs : List ℕ) (emptyAnswer : Bool) (cmd : Command) (flag : Bool)
    (F : Counter → ℕ) (buf : List Bool) :
    RunLe (program cs emptyAnswer) (counterSum F + 1)
      (cfg (some (cleaning cmd)) flag [] F buf [])
      (cfg (some (sending cmd)) false [] (fun _ => 0) buf []) := by
  generalize heq : counterSum F = n
  induction n using Nat.strong_induction_on generalizing F flag with
  | h n ih =>
    by_cases zero : counterSum F = 0
    · have h := cleaningStep cs emptyAnswer cmd flag F buf
      rw [if_pos zero] at h
      exact (Run.head h (Run.zero _)).le (by omega)
    · have h := cleaningStep cs emptyAnswer cmd flag F buf
      rw [if_neg zero] at h
      have r := ih (counterSum (lowered F)) (by rw [← heq]; exact loweredLt F zero)
        true (lowered F) rfl
      exact (((Run.head h (Run.zero _)).le (le_refl 1)).trans r).mono
        (by have hlt := loweredLt F zero; omega)

private def nextOutput (cmd : Command) (b : Bool) (out : List Bool) : List Bool :=
  match cmd with | .check => b :: out | .answer _ => out

private theorem sendingBit (cs : List ℕ) (emptyAnswer : Bool) (cmd : Command) (flag b : Bool)
    (buf out : List Bool) :
    TM2.step (program cs emptyAnswer) (cfg (some (sending cmd)) flag [] (fun _ => 0) (b :: buf) out) =
      some (cfg (some (sending cmd)) (match cmd with | .check => b | .answer _ => false)
        [] (fun _ => 0) buf (nextOutput cmd b out)) := by
  cases cmd <;> simp [TM2.step, program, sendingCode, cfg, TM2.stepAux, nextOutput]

private theorem sendingEnd (cs : List ℕ) (emptyAnswer : Bool) (cmd : Command) (flag : Bool)
    (out : List Bool) :
    TM2.step (program cs emptyAnswer) (cfg (some (sending cmd)) flag [] (fun _ => 0) [] out) =
      some (cfg none false [] (fun _ => 0) [] (encode cmd out ++
        (match cmd with | .check => [] | .answer _ => out))) := by
  cases cmd <;> simp [TM2.step, program, sendingCode, cfg, TM2.stepAux, finish, pushList, encode]

private def sent (cmd : Command) (buf out : List Bool) : List Bool :=
  match cmd with
  | .check => true :: (buf.reverse ++ out)
  | .answer a => [false, a] ++ out

theorem sendRun (cs : List ℕ) (emptyAnswer : Bool) (cmd : Command) (flag : Bool)
    (buf out : List Bool) :
    Run (program cs emptyAnswer) (buf.length + 1)
      (cfg (some (sending cmd)) flag [] (fun _ => 0) buf out)
      (cfg none false [] (fun _ => 0) [] (sent cmd buf out)) := by
  induction buf generalizing flag out with
  | nil =>
    have h := Run.head (sendingEnd cs emptyAnswer cmd flag out) (Run.zero _)
    cases cmd <;> simpa [encode, sent] using h
  | cons b buf ih =>
    cases cmd with
    | check =>
      have h := Run.head (sendingBit cs emptyAnswer .check flag b buf out) (ih b (b :: out))
      simpa [sent, List.reverse_cons, List.append_assoc] using h
    | answer a =>
      exact Run.head (sendingBit cs emptyAnswer (.answer a) flag b buf out) (ih false out)

private theorem chooseStep (cs : List ℕ) (emptyAnswer inBound flag : Bool)
    (F : Counter → ℕ) (buf : List Bool) :
    TM2.step (program cs emptyAnswer)
      (cfg (some (.inr (.inl inBound))) flag [] F buf []) =
      some (if F .argument = 0 then
        cfg (some (cleaning (.answer (buf.tail.isEmpty && emptyAnswer))))
          buf.tail.isEmpty [] F buf.tail []
        else cfg (some (cleaning (if inBound then .check else .answer false)))
          false [] F buf []) := by
  have h (n : ℕ) : (cnt () n).head?.isNone = decide (n = 0) := by cases n <;> rfl
  simp only [TM2.step, cfg, program, choose, TM2.stepAux, atCounter, h]
  have he' : buf[1]?.isNone = buf.tail.isEmpty := by
    cases buf with
    | nil => rfl
    | cons b bs => cases bs <;> rfl
  cases inBound <;> by_cases hz : F .argument = 0 <;> simp [hz, he']

private theorem bufferIfEmpty (w : List Bool) :
    ((bitEncode (([] : List Bool), w)).reverse).tail.isEmpty = w.isEmpty := by
  cases w with
  | nil => rfl
  | cons b w =>
    have len := verifierInputLength [] (b :: w)
    have h : ((bitEncode (([] : List Bool), b :: w)).reverse).tail.length ≠ 0 := by
      rw [List.length_tail, List.length_reverse, len]
      simp
    exact Bool.eq_false_iff.mpr (fun ht => h (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp ht)))

private theorem embedsDispatch (cs : List ℕ) (emptyAnswer : Bool) :
    Embeds embed (Sum.inr : DispatchLabel cs → Label cs)
      (TaggedWitnessGate.dispatch cs (fun _ => .halt)) (program cs emptyAnswer) := by
  intro l
  cases l <;> exact (by first | exact Or.inr rfl | exact Or.inl rfl)

noncomputable def machine (cs : List ℕ) (emptyAnswer : Bool) : FinTM2 where
  K := Stack
  k₀ := source
  k₁ := output
  Γ := Γ
  Λ := Label cs
  main := .inr (.inr TaggedWitnessGate.leftLabel)
  σ := Bool
  initialState := false
  m := program cs emptyAnswer

private theorem initial (cs : List ℕ) (b : Bool) (src : List TaggedRecoder.Symbol) :
    initList (machine cs b) src =
      cfg (some (.inr (.inr TaggedWitnessGate.leftLabel))) false src (fun _ => 0) [] [] := by
  simp only [initList, machine, cfg]
  congr 1
  funext k
  rcases k with _ | (_ | (_ | c)) <;> rfl

private theorem final (cs : List ℕ) (b : Bool) (out : List Bool) :
    haltList (machine cs b) out = cfg none false [] (fun _ => 0) [] out := by
  simp only [haltList, machine, cfg]
  congr 1
  funext k
  rcases k with _ | (_ | (_ | c)) <;> rfl

private theorem sumBound (p : Polynomial ℕ) (x w : List Bool) (F : Counter → ℕ)
    (hF : CounterBound F (update (counters x w) .accumulator (p.eval x.length))) :
    counterSum F ≤ x.length + w.length + p.eval x.length := by
  have ha := hF.1 .argument
  have hw := hF.1 .witness
  have hp := hF.1 .accumulator
  have hi := hF.1 .index
  have hd := hF.1 .product
  have ht := hF.1 .temporary
  simp [counters] at ha hw hp hi hd ht
  unfold counterSum
  omega

/-- A complete TM2 transducer emits a command, clears all scratch stacks, and
restores the state required by Mathlib's halting configuration. -/
noncomputable def commandMachine (p : Polynomial ℕ) (emptyAnswer : Bool) :
    TM2ComputableInPolyTime (fun pair : List Bool × List Bool => taggedPair pair.1 pair.2) (id : List Bool → List Bool)
      (fun pair : List Bool × List Bool =>
        encode (select emptyAnswer p pair.1 pair.2) (bitEncode pair)) := Classical.choice (by
  obtain ⟨cs, time, gate⟩ := TaggedWitnessGate.dispatchGate p
  refine
    ⟨{ tm := machine cs emptyAnswer
       inputAlphabet := Equiv.refl _
       outputAlphabet := Equiv.refl _
       time := time + p + 11 * Polynomial.X + 6
       outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  apply ComplexityTheory.PSubsetNP.ReachesIn.toEvalsToInTime
  change ComplexityTheory.PSubsetNP.ReachesIn (machine cs emptyAnswer).step
    (initList (machine cs emptyAnswer) ((taggedPair x w).map id))
    (haltList (machine cs emptyAnswer)
      ((encode (select emptyAnswer p x w) (bitEncode (x, w))).map id)) _
  rw [List.map_id, List.map_id, initial, final]
  obtain ⟨ticks, F, flag, hF, htime, r⟩ := gate x w
  let buf := (bitEncode (x, w)).reverse
  have agree : Agree embed (TaggedWitnessGate.contents (taggedPair x w) (fun _ => 0) [])
      (contents (taggedPair x w) (fun _ => 0) [] []) := by
    intro k
    change _ = (TaggedWitnessGate.contents (taggedPair x w) (fun _ => 0) [] k).map id
    rw [List.map_id]
    rfl
  obtain ⟨S, run, agrees, frame⟩ := run_embed Sum.inr (embedsDispatch cs emptyAnswer)
    ticks _ _ _ _ _ _ _ (r (fun _ => .halt)) agree
  have hS : S = contents [] F buf [] := by
    funext k
    cases k with
    | none => exact frame none (fun _ h => by cases h)
    | some k =>
      have h := agrees k
      change S (some k) = (TaggedWitnessGate.contents [] F buf k).map id at h
      rw [List.map_id] at h
      exact h
  rw [hS] at run
  have ha : F .argument = x.length := by simpa [counters] using hF.2
  have chooseRun := chooseStep cs emptyAnswer (decide (w.length ≤ p.eval x.length)) flag F buf
  rw [ha] at chooseRun
  have hsum := sumBound p x w F hF
  have len := taggedLength x w
  have htimeMono := Polynomial.eval_mono_nat time (show x.length ≤ (taggedPair x w).length by omega)
  have hpMono := Polynomial.eval_mono_nat p (show x.length ≤ (taggedPair x w).length by omega)
  have hbuf : buf.length = 6 * x.length + 1 + 3 * w.length := by
    simp [buf, verifierInputLength]
  let cmd := select emptyAnswer p x w
  have hsend : ∃ flag' buf', buf'.length ≤ buf.length ∧
      sent cmd buf' [] = encode cmd (bitEncode (x, w)) ∧
      TM2.step (program cs emptyAnswer)
        (cfg (some (.inr (.inl (decide (w.length ≤ p.eval x.length))))) flag [] F buf []) =
        some (cfg (some (cleaning cmd)) flag' [] F buf' []) := by
    by_cases hx : x = []
    · subst x
      refine ⟨w.isEmpty, buf.tail, by simp, ?_, ?_⟩
      · simp [cmd, select, sent, encode]
      · simp only [List.length_nil, buf, bufferIfEmpty] at chooseRun
        simpa [cmd, select, buf] using chooseRun
    · have hxlen : x.length ≠ 0 := by simpa using hx
      refine ⟨false, buf, le_rfl, ?_, ?_⟩
      · cases h : cmd <;> simp [sent, encode, buf]
      · simpa [cmd, select, List.isEmpty_iff, hx, hxlen] using chooseRun
  obtain ⟨flag', buf', hbuf', hout, branch⟩ := hsend
  have drain := clearRun cs emptyAnswer cmd flag' F buf'
  have send := sendRun cs emptyAnswer cmd false buf' []
  rw [hout] at send
  have full := ((run.trans (Run.head branch (Run.zero _))).le (Nat.add_le_add_right htime 1)).trans
    (drain.trans (send.le le_rfl))
  exact full.mono (by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega))

end LemmaPilot.CookLevin.GateCommand

#print axioms LemmaPilot.CookLevin.GateCommand.commandMachine
