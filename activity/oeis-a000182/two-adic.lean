/-- Coefficient action of the tangent derivation on a polynomial with natural
coefficients. The zero factor at j = 0 makes truncated subtraction harmless. -/
def tangentStep (c : Nat → Nat) (j : Nat) : Nat :=
  (j + 1) * c (j + 1) + (j - 1) * c (j - 1)

theorem tangentStep_pair (c : Nat → Nat) (j : Nat) :
    tangentStep (tangentStep c) j =
      (j + 1) * (j + 2) * c (j + 2) + 2 * j^2 * c j +
        (j - 1) * (j - 2) * c (j - 2) := by
  cases j with
  | zero => simp [tangentStep]
  | succ j =>
    simp only [tangentStep]
    have h : (j + 1 + 1 - 1) = j + 1 := by omega
    have h' : j + 1 - 1 + 1 = j + 1 := by omega
    have h'' : j + 1 - 1 - 1 = j + 1 - 2 := by omega
    rw [h, h', h'']
    have hj : j + 1 - 1 = j := by omega
    rw [hj]
    grind

theorem consecutive_even (k : Nat) : 2 ∣ k * (k + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2*m ∨ k = 2*m+1 := ⟨k/2, by omega⟩
  rcases hm with h | h
  · refine ⟨m * (k+1), ?_⟩
    calc
      k*(k+1) = (2*m)*(k+1) := congrArg (fun a => a*(k+1)) h
      _ = _ := Nat.mul_assoc ..
  · refine ⟨k * (m+1), ?_⟩
    have e : k+1 = 2*(m+1) := by omega
    rw [e]
    ac_rfl

theorem tangentStep_pair_even (c : Nat → Nat) (j : Nat) :
    2 ∣ tangentStep (tangentStep c) j := by
  rw [tangentStep_pair]
  obtain ⟨a, ha⟩ := consecutive_even (j+1)
  have low : 2 ∣ (j-1)*(j-2) := by
    by_cases hj : 2 ≤ j
    · have e : j-1 = (j-2)+1 := by omega
      have he := consecutive_even (j-2)
      rw [← e, Nat.mul_comm (j-2)] at he
      exact he
    · have e : j-2 = 0 := by omega
      simp [e]
  obtain ⟨b, hb⟩ := low
  refine ⟨a*c (j+2) + j^2*c j + b*c (j-2), ?_⟩
  rw [ha, hb]
  grind

#print axioms tangentStep_pair_even

theorem tangentStep_scale (d : Nat) (c : Nat → Nat) (j : Nat) :
    tangentStep (fun k => d * c k) j = d * tangentStep c j := by
  unfold tangentStep
  grind

def tangentSteps (c : Nat → Nat) : Nat → Nat → Nat
  | 0 => c
  | n + 1 => tangentStep (tangentSteps c n)

/-- Two coefficient steps supply a factor of two at every position. -/
theorem tangentSteps_even_iterate (c : Nat → Nat) (r : Nat) :
    ∃ e : Nat → Nat, ∀ j, tangentSteps c (2*r) j = 2^r * e j := by
  induction r with
  | zero => exact ⟨c, by intro j; simp [tangentSteps]⟩
  | succ r ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨fun j => tangentStep (tangentStep e) j / 2, ?_⟩
    intro j
    have hfun : tangentSteps c (2*r) = fun k => 2^r * e k := funext he
    have hs : 2*(r+1) = (2*r+1)+1 := by omega
    rw [hs, tangentSteps, tangentSteps, hfun]
    have eq : tangentStep (fun k => 2^r * e k) = fun k => 2^r * tangentStep e k :=
      funext (tangentStep_scale _ _)
    rw [eq, tangentStep_scale]
    have hh := Nat.mul_div_cancel' (tangentStep_pair_even e j)
    rw [Nat.pow_succ, Nat.mul_assoc, hh]

#print axioms tangentSteps_even_iterate
