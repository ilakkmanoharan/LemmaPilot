import Pkg
import Mathlib.Data.List.Infix
import Mathlib.Algebra.Polynomial.Inductions

set_option backward.isDefEq.respectTransparency false

namespace LemmaPilot.CookLevin.UnaryHorner
open Turing Function PvsNP.Prog PvsNP.Pre
open PvsNP.D3OH (SK SΓ st emitS drainS mulS mulS_run)
open PvsNP.D3Fam (MS)

inductive Counter
  | argument | accumulator | index | product | temporary | witness
  deriving DecidableEq, Fintype

inductive Phase
  | multiply (s : MS)
  | clear
  | move
  | add
  deriving Fintype

/-- One Horner instruction over unary counters. The witness counter is preserved. -/
def stage {Label : Type} (coefficient : ℕ) (label : Phase → Label)
    (next : Label) : Phase → TM2.Stmt (SΓ Counter) Label Bool
  | .multiply s => mulS .accumulator .index .argument .product .temporary
      (fun t => label (.multiply t)) (label .clear) s
  | .clear => xfer (.c .accumulator) [] (label .clear) (label .move)
  | .move => xfer (.c .product) (tg [.accumulator]) (label .move) (label .add)
  | .add => emitR (.c .accumulator) (List.replicate coefficient ()) next

def cost (value argument : ℕ) : ℕ := value * (3 * argument + 5) + 5

private theorem moveCounters (F : Counter → ℕ) :
    xf (update (update F .product (F .accumulator * F .argument)) .accumulator 0)
        .product [.accumulator] =
      update (update F .accumulator (F .accumulator * F .argument)) .product 0 := by
  funext c
  cases c <;> simp [xf, update]

theorem stageRun {Label : Type} {program : Label → TM2.Stmt (SΓ Counter) Label Bool}
    {coefficient : ℕ} {label : Phase → Label} {next : Label}
    (code : ∀ phase, program (label phase) = stage coefficient label next phase)
    (F : Counter → ℕ) (indexZero : F .index = 0) (productZero : F .product = 0)
    (tempZero : F .temporary = 0) (flag : Bool) (out : List Bool) :
    Run program (cost (F .accumulator) (F .argument))
      ⟨some (label (.multiply .head)), flag, st F out⟩
      ⟨some next, false, st (update F .accumulator
        (F .accumulator * F .argument + coefficient)) out⟩ := by
  have multiply := mulS_run (M := program) (a := Counter.accumulator) (ad := Counter.index)
    (b := Counter.argument) (c := Counter.product) (t := Counter.temporary)
    (mk := fun phase => label (.multiply phase)) (next := label .clear)
    (fun phase => code (.multiply phase)) (by decide) F indexZero tempZero flag out
  simp only [productZero, Nat.add_zero] at multiply
  let afterMul := update F .product (F .accumulator * F .argument)
  have clear := drainS (M := program) (x := Counter.accumulator)
    (code .clear) afterMul false out
  let afterClear := update afterMul .accumulator 0
  have move := xferS (M := program) (x := Counter.product) (ys := [.accumulator])
    (code .move) (by simp) (by decide) afterClear false out
  have add := emitS (M := program) (x := Counter.accumulator) (n := coefficient)
    (code .add) (xf afterClear Counter.product [Counter.accumulator]) false out
  have h := multiply.trans (clear.trans (move.trans add))
  have htime₁ : afterMul .accumulator = F .accumulator := by simp [afterMul]
  have htime₂ : afterClear .product = F .accumulator * F .argument := by
    simp [afterClear, afterMul, update]
  rw [htime₁, htime₂] at h
  have hst : update (xf afterClear Counter.product [.accumulator]) .accumulator
      (coefficient + xf afterClear Counter.product [.accumulator] .accumulator) =
        update F .accumulator (F .accumulator * F .argument + coefficient) := by
    change update (xf (update (update F .product (F .accumulator * F .argument)) .accumulator 0)
        .product [.accumulator]) .accumulator _ = _
    simp only [afterClear, afterMul, moveCounters]
    funext c
    cases c <;> simp [update, productZero, Nat.add_comm]
  rw [hst] at h
  exact h.of_eq (by unfold cost; ring)

/-- A label stores one of the finitely many suffixes of the fixed coefficient list. -/
abbrev Suffix (coeffs : List ℕ) := ↥coeffs.tails.toFinset
abbrev Label (coeffs : List ℕ) := Suffix coeffs × Phase

private theorem tailMem {coeffs cs : List ℕ} (h : cs ∈ coeffs.tails.toFinset) :
    cs.tail ∈ coeffs.tails.toFinset := by
  simp only [List.mem_toFinset, List.mem_tails] at *
  exact (List.tail_suffix cs).trans h

def entry {coeffs : List ℕ} (cs : Suffix coeffs) : Label coeffs :=
  (cs, .multiply .head)

def program (coeffs : List ℕ) (label : Label coeffs)
    (post : Phase → TM2.Stmt (SΓ Counter) (Label coeffs) Bool := fun _ => .halt) : TM2.Stmt (SΓ Counter) (Label coeffs) Bool :=
  match _h : label.1.val with
  | [] => post label.2
  | c :: _ => stage c (fun phase => (label.1, phase))
      (entry ⟨label.1.val.tail, tailMem label.1.property⟩) label.2

def value (n : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | c :: cs, a => value n cs (a * n + c)

def steps (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => cost a n + steps n cs (a * n + c)

theorem programRun {coeffs : List ℕ} (cs : List ℕ) (mem : cs ∈ coeffs.tails.toFinset)
    (F : Counter → ℕ) (indexZero : F .index = 0) (prodZero : F .product = 0)
    (tempZero : F .temporary = 0) (flag : Bool) (out : List Bool)
    (post : Phase → TM2.Stmt (SΓ Counter) (Label coeffs) Bool := fun _ => .halt) :
    ∃ finalFlag,
      Run (fun l => program coeffs l post) (steps (F .argument) cs (F .accumulator))
        ⟨some (entry ⟨cs, mem⟩), flag, st F out⟩
        ⟨some (entry ⟨[], by simp⟩), finalFlag, st (update F .accumulator
          (value (F .argument) cs (F .accumulator))) out⟩ := by
  induction cs generalizing F flag with
  | nil =>
    have heq : update F Counter.accumulator (F Counter.accumulator) = F := by
      funext c
      cases c <;> simp
    exact ⟨flag, by simpa [steps, value, heq] using (Run.zero (M := fun l => program coeffs l post)
      ⟨some (entry ⟨[], mem⟩), flag, st F out⟩)⟩
  | cons c cs ih =>
    let F' := update F Counter.accumulator (F .accumulator * F .argument + c)
    have mem' : cs ∈ coeffs.tails.toFinset := tailMem mem
    have hstage := stageRun (program := fun l => program coeffs l post) (coefficient := c)
      (label := fun phase => (⟨c :: cs, mem⟩, phase)) (next := entry ⟨cs, mem'⟩)
      (fun phase => by simp [program]) F indexZero prodZero tempZero flag out
    obtain ⟨finalFlag, htail⟩ := ih mem' F'
      (by simpa [F'] using indexZero) (by simpa [F'] using prodZero)
      (by simpa [F'] using tempZero) false
    have ha : F' Counter.argument = F .argument := by simp [F']
    have hv : F' Counter.accumulator = F .accumulator * F .argument + c := by simp [F']
    rw [ha, hv] at htail
    have hup (v : ℕ) : update F' Counter.accumulator v = update F Counter.accumulator v := by
      funext j
      cases j <;> simp [F']
    rw [hup] at htail
    exact ⟨finalFlag, hstage.trans htail⟩

theorem valueIsPoly (cs : List ℕ) {a : ℕ → ℕ} (ha : IsPoly a) :
    IsPoly (fun n => value n cs (a n)) := by
  induction cs generalizing a with
  | nil => exact ha
  | cons c cs ih => exact ih ((ha.mul IsPoly.id).add (IsPoly.const c))

theorem stepsIsPoly (cs : List ℕ) {a : ℕ → ℕ} (ha : IsPoly a) :
    IsPoly (fun n => steps n cs (a n)) := by
  induction cs generalizing a with
  | nil => exact IsPoly.const 0
  | cons c cs ih =>
    have head : IsPoly (fun n => cost (a n) n) :=
      (ha.mul (((IsPoly.const 3).mul IsPoly.id).add (IsPoly.const 5))).add (IsPoly.const 5)
    exact head.add (ih ((ha.mul IsPoly.id).add (IsPoly.const c)))

theorem valueAppend (n : ℕ) (as bs : List ℕ) (a : ℕ) :
    value n (as ++ bs) a = value n bs (value n as a) := by
  induction as generalizing a with
  | nil => rfl
  | cons c cs ih => exact ih _

/-- Every witness polynomial admits a fixed, most-significant-first coefficient program. -/
theorem polynomialCoefficients (p : Polynomial ℕ) :
    ∃ cs : List ℕ, ∀ n, value n cs 0 = p.eval n := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[], fun _ => by simp [value]⟩
  | MX p _ ih =>
    obtain ⟨cs, hcs⟩ := ih
    exact ⟨cs ++ [0], fun n => by simp [valueAppend, value, hcs]⟩
  | MC p a coeffZero _ ih =>
    obtain ⟨cs, hcs⟩ := ih
    obtain ⟨bs, hb⟩ : ∃ bs : List ℕ, ∀ n, value n cs 0 = value n bs 0 * n := by
      cases cs using List.reverseRecOn with
      | nil => exact ⟨[], fun _ => by simp [value]⟩
      | append_singleton pre last =>
        have eq := hcs 0
        simp [valueAppend, value, ← Polynomial.coeff_zero_eq_eval_zero, coeffZero] at eq
        exact ⟨pre, fun n => by simp [valueAppend, value, eq]⟩
    exact ⟨bs ++ [a], fun n => by simp [valueAppend, value, ← hb, hcs]⟩

/-- From preloaded counters, the finite program evaluates any fixed natural polynomial.
The witness counter and the input-length counter remain available after evaluation. -/
theorem evalPolynomialRun (p : Polynomial ℕ) :
    ∃ (coeffs : List ℕ) (time : Polynomial ℕ), ∀ (post : Phase → TM2.Stmt (SΓ Counter) (Label coeffs) Bool) (F : Counter → ℕ),
      F .accumulator = 0 → F .index = 0 → F .product = 0 → F .temporary = 0 →
      ∀ (flag : Bool) (out : List Bool), ∃ finalFlag,
        RunLe (fun l => program coeffs l post) (time.eval (F .argument))
          ⟨some (entry ⟨coeffs, by simp [List.mem_tails]⟩), flag, st F out⟩
          ⟨some (entry ⟨[], by simp⟩), finalFlag,
            st (update F .accumulator (p.eval (F .argument))) out⟩ := by
  obtain ⟨coeffs, correct⟩ := polynomialCoefficients p
  obtain ⟨time, budget⟩ := stepsIsPoly coeffs (IsPoly.const 0)
  refine ⟨coeffs, time, fun post F ha hi hp ht flag out => ?_⟩
  obtain ⟨finalFlag, h⟩ := programRun (coeffs := coeffs) coeffs (by simp [List.mem_tails]) F hi hp ht flag out post
  rw [ha, correct] at h
  exact ⟨finalFlag, h.le (Nat.le_of_eq (budget (F .argument)))⟩

end LemmaPilot.CookLevin.UnaryHorner

#print axioms LemmaPilot.CookLevin.UnaryHorner.stageRun
#print axioms LemmaPilot.CookLevin.UnaryHorner.programRun
#print axioms LemmaPilot.CookLevin.UnaryHorner.stepsIsPoly
#print axioms LemmaPilot.CookLevin.UnaryHorner.polynomialCoefficients
#print axioms LemmaPilot.CookLevin.UnaryHorner.evalPolynomialRun
