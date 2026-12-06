import UnaryHorner
import VerifierAdapter

namespace LemmaPilot.CookLevin.WitnessGate
open Turing Function PvsNP.Prog PvsNP.Pre
open PvsNP.D3OH (SΓ st)
open UnaryHorner

private def exitLabel (cs : List ℕ) (phase : Phase) : Label cs :=
  (⟨[], by simp⟩, phase)

def decisionLabel (cs : List ℕ) (accept : Bool) : Label cs :=
  exitLabel cs (if accept then .move else .add)

/-- Continue the polynomial program with a destructive unary comparison. -/
def gateTail (cs : List ℕ) : Phase → TM2.Stmt (SΓ Counter) (Label cs) Bool
  | .multiply .head => decr (.c .witness) (decisionLabel cs true) (exitLabel cs .clear)
  | .clear => decr (.c .accumulator) (decisionLabel cs false) (exitLabel cs (.multiply .head))
  | _ => .halt

def gateProgram (cs : List ℕ) (l : Label cs) : TM2.Stmt (SΓ Counter) (Label cs) Bool :=
  program cs l (gateTail cs)

@[simp] theorem gateDecisionHalts (cs : List ℕ) (answer : Bool) :
    gateProgram cs (decisionLabel cs answer) = .halt := by
  cases answer <;> rfl

def CounterBound (F H : Counter → ℕ) : Prop :=
  (∀ c, F c ≤ H c) ∧ F .argument = H .argument

theorem CounterBound.trans {F G H : Counter → ℕ} (h : CounterBound F G)
    (k : CounterBound G H) : CounterBound F H :=
  ⟨fun c => (h.1 c).trans (k.1 c), h.2.trans k.2⟩

private theorem counterDecreased (F : Counter → ℕ) (c : Counter)
    (harg : c ≠ .argument) (n : ℕ) (hn : n ≤ F c) :
    CounterBound (update F c n) F := by
  refine ⟨fun j => ?_, by simp [harg.symm]⟩
  by_cases h : j = c
  · subst j; simpa
  · simp [h]

theorem compareRun (cs : List ℕ) (F : Counter → ℕ) (flag : Bool) (out : List Bool) :
    ∃ F' flag', CounterBound F' F ∧
      RunLe (gateProgram cs) (2 * F .witness + 1)
        ⟨some (exitLabel cs (.multiply .head)), flag, st F out⟩
        ⟨some (decisionLabel cs (decide (F .witness ≤ F .accumulator))), flag', st F' out⟩ := by
  generalize hw : F .witness = w
  induction w generalizing F flag with
  | zero =>
    have r := decS_zero (M := gateProgram cs) (x := Counter.witness)
      (self := exitLabel cs (.multiply .head)) (ifZero := decisionLabel cs true)
      (ifPos := exitLabel cs .clear) rfl F hw flag out
    exact ⟨F, false, ⟨fun _ => le_rfl, rfl⟩, by simpa [hw] using r.le (le_refl 1)⟩
  | succ w ih =>
    let G := update F Counter.witness w
    have r := decS_pos (M := gateProgram cs) (x := Counter.witness)
      (self := exitLabel cs (.multiply .head)) (ifZero := decisionLabel cs true)
      (ifPos := exitLabel cs .clear) rfl F hw flag out
    have hG : CounterBound G F := counterDecreased F .witness (by decide) w (by omega)
    have ha : G Counter.accumulator = F .accumulator := by simp [G]
    cases hb : F .accumulator with
    | zero =>
      have s := decS_zero (M := gateProgram cs) (x := Counter.accumulator)
        (self := exitLabel cs .clear) (ifZero := decisionLabel cs false)
        (ifPos := exitLabel cs (.multiply .head)) rfl G (ha.trans hb) true out
      exact ⟨G, false, hG, by simpa [hw, hb] using (r.trans s).le (show 2 ≤ 2 * (w + 1) + 1 by omega)⟩
    | succ a =>
      let H := update G Counter.accumulator a
      have s := decS_pos (M := gateProgram cs) (x := Counter.accumulator)
        (self := exitLabel cs .clear) (ifZero := decisionLabel cs false)
        (ifPos := exitLabel cs (.multiply .head)) rfl G (ha.trans hb) true out
      have hHw : H Counter.witness = w := by simp [H, G]
      have hHa : H Counter.accumulator = a := by simp [H]
      have hH : CounterBound H G := counterDecreased G .accumulator (by decide) a (by omega)
      obtain ⟨F', flag', hF, t⟩ := ih H true hHw
      simp only [hHa] at t
      refine ⟨F', flag', (hF.trans hH).trans hG, ?_⟩
      simpa [hw, hb, Nat.succ_le_succ_iff, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.mul_add, Nat.add_mul, Nat.mul_comm] using ((r.trans s).le (le_refl 2)).trans t

/-- With both lengths loaded, a single finite program evaluates the polynomial
and reaches the accept or reject label within the stated bound. -/
theorem boundedGate (p : Polynomial ℕ) :
    ∃ (cs : List ℕ) (time : Polynomial ℕ), ∀ (F : Counter → ℕ),
      F .accumulator = 0 → F .index = 0 → F .product = 0 → F .temporary = 0 →
      ∀ (flag : Bool) (out : List Bool), ∃ F' flag',
        CounterBound F' (update F .accumulator (p.eval (F .argument))) ∧
        RunLe (gateProgram cs) (time.eval (F .argument) + (2 * F .witness + 1))
          ⟨some (entry ⟨cs, by simp [List.mem_tails]⟩), flag, st F out⟩
          ⟨some (decisionLabel cs (decide (F .witness ≤ p.eval (F .argument)))),
            flag', st F' out⟩ := by
  obtain ⟨cs, time, eval⟩ := evalPolynomialRun p
  refine ⟨cs, time, fun F ha hi hp ht flag out => ?_⟩
  obtain ⟨flag', evalRun⟩ := eval (gateTail cs) F ha hi hp ht flag out
  obtain ⟨F', flag'', hF, cmpRun⟩ := compareRun cs
    (update F .accumulator (p.eval (F .argument))) flag' out
  simp only [update_self] at cmpRun
  have hw : update F Counter.accumulator (p.eval (F .argument)) .witness = F .witness := by simp
  rw [hw] at cmpRun
  exact ⟨F', flag'', hF, evalRun.trans cmpRun⟩

end LemmaPilot.CookLevin.WitnessGate

#print axioms LemmaPilot.CookLevin.WitnessGate.boundedGate
