import VerifierAdapter

namespace LemmaPilot.CookLevin.UnaryCompare
open Turing
open ComplexityTheory.PSubsetNP (ReachesIn)

abbrev Stack := Option Bool
abbrev input : Stack := none
abbrev counter : Stack := some false
abbrev output : Stack := some true

abbrev Alphabet : Stack → Type
  | none => Bool
  | some false => Unit
  | some true => Bool

-- The labels read the first count, match the second count, then clear the stacks.
abbrev Label := Option Bool
abbrev read : Label := none
abbrev compare : Label := some false
abbrev finish : Label := some true
abbrev Control := Option Bool × Bool
abbrev Stmt := TM2.Stmt Alphabet Label Control

def complete (answer : Bool) : Stmt :=
  .load (fun _ => (none, answer)) (.goto fun _ => finish)

def program : Label → Stmt
  | none => .pop input (fun s bit => (bit, s.2))
      (.branch (fun s => s.1.getD false)
        (.push counter (fun _ => ()) (.goto fun _ => read))
        (.goto fun _ => compare))
  | some false => .pop input (fun s bit => (bit, s.2))
      (.branch (fun s => s.1.isNone) (complete true)
        (.pop counter (fun s unit => (s.1, unit.isNone))
          (.branch Prod.snd (complete false) (.goto fun _ => compare))))
  | some true => .pop input (fun s bit => (bit, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => finish)
        (.pop counter (fun s unit => (some unit.isSome, s.2))
          (.branch (fun s => s.1.getD false) (.goto fun _ => finish)
            (.push output Prod.snd (.load (fun _ => (none, false)) .halt)))))

abbrev machine : FinTM2 where
  K := Stack
  k₀ := input
  k₁ := output
  Γ := Alphabet
  Λ := Label
  main := read
  σ := Control
  initialState := (none, false)
  m := program

def contents (src : List Bool) (count : List Unit) (out : List Bool) :
    ∀ k, List (Alphabet k)
  | none => src
  | some false => count
  | some true => out

def cfg (label : Label) (s : Control) (src : List Bool) (count : List Unit) : machine.Cfg :=
  ⟨some label, s, contents src count []⟩

@[simp] theorem inputUpdate (src src' : List Bool) (count : List Unit) (out : List Bool) :
    Function.update (contents src count out) input src' = contents src' count out := by
  funext k
  rcases k with _ | (_ | _) <;> simp [contents, Function.update]

@[simp] theorem counterUpdate (src : List Bool) (count count' : List Unit) (out : List Bool) :
    Function.update (contents src count out) counter count' = contents src count' out := by
  funext k
  rcases k with _ | (_ | _) <;> simp [contents, Function.update]

@[simp] theorem outputUpdate (src : List Bool) (count : List Unit) (out out' : List Bool) :
    Function.update (contents src count out) output out' = contents src count out' := by
  funext k
  rcases k with _ | (_ | _) <;> simp [contents, Function.update]

private theorem readOne (s : Control) (src : List Bool) (count : List Unit) :
    machine.step (cfg read s (true :: src) count) =
      some (cfg read (some true, s.2) src (() :: count)) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents]; rfl

private theorem readSeparator (s : Control) (src : List Bool) (count : List Unit) :
    machine.step (cfg read s (false :: src) count) =
      some (cfg compare (some false, s.2) src count) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents]; rfl

private theorem compareStep (s : Control) (src : List Bool) (count : List Unit) :
    machine.step (cfg compare s (true :: src) (() :: count)) =
      some (cfg compare (some true, false) src count) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents]; rfl

private theorem compareAccept (s : Control) (count : List Unit) :
    machine.step (cfg compare s [] count) = some (cfg finish (none, true) [] count) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents, complete]; rfl

private theorem compareReject (s : Control) (src : List Bool) :
    machine.step (cfg compare s (true :: src) []) = some (cfg finish (none, false) src []) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents, complete]; rfl

private theorem clearInput (s : Control) (b : Bool) (src : List Bool) (count : List Unit) :
    machine.step (cfg finish s (b :: src) count) = some (cfg finish (some b, s.2) src count) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents]; rfl

private theorem clearCounter (s : Control) (count : List Unit) :
    machine.step (cfg finish s [] (() :: count)) = some (cfg finish (some true, s.2) [] count) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents]; rfl

private theorem finishOutput (s : Control) :
    machine.step (cfg finish s [] []) = some (haltList machine [s.2]) := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, contents, haltList]
  congr 2
  funext k
  rcases k with _ | (_ | _) <;> rfl

private theorem finishAll (s : Control) (src : List Bool) (count : List Unit) :
    ReachesIn machine.step (cfg finish s src count) (haltList machine [s.2])
      (src.length + count.length + 1) := by
  induction src generalizing s with
  | nil =>
    induction count generalizing s with
    | nil => exact ReachesIn.single (finishOutput s)
    | cons a count ih =>
      cases a
      have h := (ReachesIn.single (clearCounter s count)).trans (ih (some true, s.2))
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | cons b src ih =>
    have h := (ReachesIn.single (clearInput s b src count)).trans (ih (some b, s.2))
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem compareAll (m n : ℕ) (s : Control) :
    ReachesIn machine.step (cfg compare s (List.replicate m true) (List.replicate n ()))
      (haltList machine [decide (m ≤ n)]) (m + n + 2) := by
  induction m generalizing n s with
  | zero =>
    have h := (ReachesIn.single (compareAccept s (List.replicate n ()))).trans
      (finishAll (none, true) [] (List.replicate n ()))
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | succ m ih =>
    cases n with
    | zero =>
      have h := (ReachesIn.single (compareReject s (List.replicate m true))).trans
        (finishAll (none, false) (List.replicate m true) [])
      apply ReachesIn.mono _ (show 1 + (m + 1) ≤ m + 1 + 0 + 2 by omega)
      simpa [List.replicate_succ] using h
    | succ n =>
      have h := (ReachesIn.single
        (compareStep s (List.replicate m true) (List.replicate n ()))).trans
        (ih n (some true, false))
      apply ReachesIn.mono _ (show 1 + (m + n + 2) ≤ m + 1 + (n + 1) + 2 by omega)
      simpa [List.replicate_succ] using h

private theorem readAll (n : ℕ) (s : Control) (rest : List Bool) (count : List Unit) :
    ReachesIn machine.step (cfg read s (List.replicate n true ++ false :: rest) count)
      (cfg compare (some false, s.2) rest (List.replicate n () ++ count)) (n + 1) := by
  induction n generalizing s count with
  | zero => exact ReachesIn.single (readSeparator s rest count)
  | succ n ih =>
    have h := (ReachesIn.single
      (readOne s (List.replicate n true ++ false :: rest) count)).trans
      (ih (some true, s.2) (() :: count))
    have shift : ∀ j : ℕ, List.replicate j () ++ () :: count = () :: (List.replicate j () ++ count) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp only [List.replicate_succ, List.cons_append, ih]
    simpa [List.replicate_succ, shift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def encodeCounts (counts : ℕ × ℕ) : List Bool :=
  List.replicate counts.1 true ++ false :: List.replicate counts.2 true

private theorem initial (src : List Bool) :
    initList machine src = cfg read (none, false) src [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with _ | (_ | _) <;> rfl

/-- The machine accepts exactly when the second unary count is within the first. -/
noncomputable def compareCounts : TM2ComputableInPolyTime encodeCounts
    (fun answer : Bool => [answer]) (fun counts => decide (counts.2 ≤ counts.1)) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 1
  outputsFun counts := by
    apply ReachesIn.toEvalsToInTime
    rcases counts with ⟨n, m⟩
    change ReachesIn machine.step (initList machine ((encodeCounts (n, m)).map id))
      (haltList machine [decide (m ≤ n)]) _
    simp only [List.map_id, initial]
    have h := readAll n (none, false) (List.replicate m true) []
    simp only [List.append_nil] at h
    refine (h.trans (compareAll m n (some false, false))).mono ?_
    simp [encodeCounts, Polynomial.eval_add, Polynomial.eval_mul]
    omega

end LemmaPilot.CookLevin.UnaryCompare

#print axioms LemmaPilot.CookLevin.UnaryCompare.compareCounts
