import Std

namespace SatNeuralReduction

/-- A run records the terminal decision and the ordinary machine steps in
    each charged phase. The accounting hypothesis links it to actual work. -/
structure Run where
  answer : Bool
  phaseCosts : List Nat
  machineWork : Nat

def Correct {Input : Type} (sat : Input → Prop) (run : Input → Run) : Prop :=
  ∀ f, (run f).answer = true ↔ sat f

def Poly (bound : Nat → Nat) : Prop :=
  ∃ a d : Nat, ∀ n, bound n ≤ a * (n + 1)^d

def CountBound {Input : Type} (size : Input → Nat) (run : Input → Run) : Prop :=
  ∃ bound : Nat → Nat, Poly bound ∧ ∀ f, (run f).phaseCosts.length ≤ bound (size f)

def PhaseBound {Input : Type} (size : Input → Nat) (run : Input → Run) : Prop :=
  ∃ bound : Nat → Nat, Poly bound ∧
    ∀ f, ∀ cost ∈ (run f).phaseCosts, cost ≤ bound (size f)

def Accounted {Input : Type} (run : Input → Run) : Prop :=
  ∀ f, (run f).machineWork ≤ (run f).phaseCosts.sum

theorem sum_le_count_mul (xs : List Nat) (cap : Nat)
    (h : ∀ x ∈ xs, x ≤ cap) : xs.sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem checked_reduction {Input : Type} (sat : Input → Prop)
    (size : Input → Nat) (run : Input → Run)
    (correct : Correct sat run) (count : CountBound size run)
    (phase : PhaseBound size run) (accounted : Accounted run) :
    Correct sat run ∧ ∃ a d : Nat, ∀ f, (run f).machineWork ≤ a * (size f + 1)^d := by
  obtain ⟨p, ⟨a, d, hp⟩, count⟩ := count
  obtain ⟨q, ⟨b, e, hq⟩, phase⟩ := phase
  refine ⟨correct, a*b, d+e, fun f => ?_⟩
  calc
    (run f).machineWork ≤ (run f).phaseCosts.sum := accounted f
    _ ≤ (run f).phaseCosts.length * q (size f) :=
      sum_le_count_mul _ _ (phase f)
    _ ≤ p (size f) * q (size f) := Nat.mul_le_mul_right _ (count f)
    _ ≤ (a * (size f + 1)^d) * (b * (size f + 1)^e) :=
      Nat.mul_le_mul (hp _) (hq _)
    _ = (a*b) * (size f + 1)^(d+e) := by
      rw [Nat.pow_add]
      ac_rfl

#print axioms checked_reduction

end SatNeuralReduction

namespace SatNeuralReduction

/-- In a binary search, only expanded cache misses schedule children.
    If every scheduled task is processed at most once, this bounds probes. -/
theorem probes_from_expanded_misses (probes misses scheduled expanded : Nat)
    (hprobes : probes ≤ scheduled) (hscheduled : scheduled ≤ 1 + 2 * expanded)
    (hexpanded : expanded ≤ misses) : probes ≤ 1 + 2 * misses := by
  omega

/-- A conservative phase model. At most n+1 passes each perform at most
    c*(n+1)^3 work. Ranking, key traversal, and stack operations are
    included in the charged passes when the model is applied. -/
theorem phase_work_model (n c : Nat) (passes : List Nat)
    (count : passes.length ≤ n+1)
    (each : ∀ cost ∈ passes, cost ≤ c*(n+1)^3) :
    passes.sum ≤ c*(n+1)^4 := by
  calc
    passes.sum ≤ passes.length * (c*(n+1)^3) := sum_le_count_mul _ _ each
    _ ≤ (n+1) * (c*(n+1)^3) := Nat.mul_le_mul_right _ count
    _ = c*(n+1)^4 := by
      rw [show (4 : Nat) = 3+1 by decide, Nat.pow_add, Nat.pow_one]
      ac_rfl

#print axioms probes_from_expanded_misses
#print axioms phase_work_model

end SatNeuralReduction
