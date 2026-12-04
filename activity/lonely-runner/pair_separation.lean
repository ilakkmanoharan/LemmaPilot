import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LonelyRunner.PairSeparation

/-- If the difference of two phases is far enough from the integers,
one of the phases has the desired clearance. -/
theorem phase_separation (α β δ : ℝ)
    (h : ∀ z : ℤ, 2 * δ ≤ |α - β - z|) :
    (∀ z : ℤ, δ ≤ |α - z|) ∨ (∀ z : ℤ, δ ≤ |β - z|) := by
  by_contra! bad
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := bad
  have heq : α - β - ((a - b : ℤ) : ℝ) = (α - a) + -(β - b) := by
    push_cast
    ring
  have sep := h (a - b)
  rw [heq] at sep
  have tri := abs_add_le (α - (a : ℝ)) (-(β - (b : ℝ)))
  rw [abs_neg] at tri
  linarith

def Clears (S : Set ℝ) (δ t : ℝ) : Prop :=
  ∀ v ∈ S, ∀ z : ℤ, δ ≤ |v * t - z|

/-- Two nonnegative times work for the retained speeds. If the omitted
speed separates their phases by at least twice the radius, one of those
very times works for every speed. -/
theorem one_of_two_times {S : Set ℝ} {V δ t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h₁ : Clears S δ t₁)
    (h₂ : Clears S δ t₂) (hsep : ∀ z : ℤ, 2 * δ ≤ |V * (t₁ - t₂) - z|) :
    ∃ t : ℝ, (t = t₁ ∨ t = t₂) ∧ 0 ≤ t ∧ Clears (insert V S) δ t := by
  have extend (t : ℝ) (hc : Clears S δ t) (hv : ∀ z : ℤ, δ ≤ |V * t - z|) :
      Clears (insert V S) δ t := by
    intro v h
    rcases Set.mem_insert_iff.mp h with rfl | hs
    · exact hv
    · exact hc v hs
  have hp := phase_separation (V * t₁) (V * t₂) δ (by simpa only [mul_sub] using hsep)
  rcases hp with h | h
  · exact ⟨t₁, Or.inl rfl, ht₁, extend t₁ h₁ h⟩
  · exact ⟨t₂, Or.inr rfl, ht₂, extend t₂ h₂ h⟩

#print axioms one_of_two_times

end LonelyRunner.PairSeparation
