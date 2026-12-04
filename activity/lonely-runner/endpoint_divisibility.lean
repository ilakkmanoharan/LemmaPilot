import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At threshold 1/d, a slow speed s with integer ratio V/s sends
either endpoint of one of its good bands into (1/d)ℤ under t ↦ V*t.
A positive-length window with two such endpoints contains a point at
which V clears 1/d. The time is explicit and nonnegative. -/

namespace LonelyRunner.EndpointDivisibility

/-- A window of positive length with endpoints on (1/(d*V))ℤ
contains a nonnegative time at which V clears 1/d. -/
theorem grid_endpoints (d : ℤ) (hd : 2 ≤ d) (V L R : ℝ) (hV : 0 < V)
    (hL : 0 ≤ L) (hLR : L < R)
    (left_grid : ∃ k : ℤ, (d:ℝ)*V*L = k)
    (right_grid : ∃ k : ℤ, (d:ℝ)*V*R = k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ∈ Set.Icc L R ∧
      ∀ z : ℤ, 1/(d:ℝ) ≤ |V*t-z| := by
  obtain ⟨k,hk⟩ := left_grid
  obtain ⟨l,hl⟩ := right_grid
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpos := mul_pos hd' hV
  have hkl : k < l := by
    exact_mod_cast (show (k:ℝ) < l by rw [←hk,←hl]; exact mul_lt_mul_of_pos_left hLR hpos)
  obtain ⟨j,hkj,hjl,hnd⟩ : ∃ j : ℤ, k ≤ j ∧ j ≤ l ∧ ¬ d ∣ j := by
    by_cases h : d ∣ k
    · refine ⟨k+1,by omega,by omega,?_⟩
      intro h'
      have h₁ : d ∣ 1 := by simpa using dvd_sub h' h
      have habs := Int.le_of_dvd (show (0:ℤ)<1 by decide) h₁
      omega
    · exact ⟨k,le_rfl,hkl.le,h⟩
  let t := (j:ℝ)/((d:ℝ)*V)
  have htL : L ≤ t := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm, hk]
    exact_mod_cast hkj
  have htR : t ≤ R := by
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm, hl]
    exact_mod_cast hjl
  refine ⟨t,hL.trans htL,⟨htL,htR⟩,?_⟩
  intro z
  have h₁ : 1 ≤ |j-d*z| := by
    have hne : j-d*z ≠ 0 := by
      intro h
      exact hnd ⟨z,by omega⟩
    have := abs_pos.mpr hne
    omega
  have h₁' : (1:ℝ) ≤ |(j:ℝ)-(d:ℝ)*z| := by exact_mod_cast h₁
  have he : V*t-z = ((j:ℝ)-(d:ℝ)*z)/d := by
    dsimp [t]
    field_simp
  rw [he,abs_div,abs_of_pos hd']
  exact div_le_div_of_nonneg_right h₁' hd'.le

/-- A nonempty retained family stays clear throughout [L,R]. Its
endpoint-owner speeds divide V in the sense of positive integer speed
ratios. If the window starts nonnegatively and has positive length,
there is a time in it that clears the retained speeds and V together. -/
theorem survives {ι : Type*} (v : ι → ℝ) (d : ℤ) (V L R : ℝ)
    (hd : 2 ≤ d) (hV : 0 < V) (hL : 0 ≤ L) (hLR : L < R)
    (hslow : ∀ t ∈ Set.Icc L R, ∀ i, ∀ z : ℤ, 1/(d:ℝ) ≤ |v i*t-z|)
    (i j : ι) (k l b c : ℤ)
    (ratioL : V = b*v i) (ratioR : V = c*v j)
    (left_hit : v i*L = k+1/(d:ℝ)) (right_hit : v j*R = l+1-1/(d:ℝ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ∈ Set.Icc L R ∧
      (∀ i, ∀ z : ℤ, 1/(d:ℝ) ≤ |v i*t-z|) ∧
      ∀ z : ℤ, 1/(d:ℝ) ≤ |V*t-z| := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hleft : ∃ a : ℤ, (d:ℝ)*V*L = a := by
    refine ⟨b*(d*k+1),?_⟩
    push_cast
    rw [ratioL, show (d:ℝ)*(b*v i)*L = (b:ℝ)*(d*(v i*L)) by ring, left_hit]
    field_simp
  have hright : ∃ a : ℤ, (d:ℝ)*V*R = a := by
    refine ⟨c*(d*(l+1)-1),?_⟩
    push_cast
    rw [ratioR, show (d:ℝ)*(c*v j)*R = (c:ℝ)*(d*(v j*R)) by ring, right_hit]
    field_simp
  obtain ⟨t,ht,hwin,hfast⟩ := grid_endpoints d hd V L R hV hL hLR hleft hright
  exact ⟨t,ht,hwin,hslow t hwin,hfast⟩

#print axioms grid_endpoints
#print axioms survives

/-- When no pair of multipliers has lcm divisible by d, at least one
of any two consecutive numerators avoids zero for all multipliers. -/
theorem consecutive_numerators {ι : Type*} (c : ι → ℤ) (d k : ℤ)
    (hlcm : ∀ i j, ¬ d ∣ (Int.lcm (c i) (c j) : ℤ)) :
    ∃ a : ℤ, (a=k ∨ a=k+1) ∧ ∀ i, ¬d ∣ a*c i := by
  classical
  by_cases hk : ∀ i, ¬d ∣ k*c i
  · exact ⟨k,Or.inl rfl,hk⟩
  · push Not at hk
    obtain ⟨i,hi⟩ := hk
    refine ⟨k+1,Or.inr rfl,?_⟩
    intro j hj
    let b : ℤ := Int.lcm (c i) (c j)
    have hbi : c i ∣ b := Int.dvd_lcm_left ..
    have hbj : c j ∣ b := Int.dvd_lcm_right ..
    have h₁ : d ∣ k*b := hi.trans (mul_dvd_mul_left k hbi)
    have h₂ : d ∣ (k+1)*b := hj.trans (mul_dvd_mul_left (k+1) hbj)
    apply hlcm i j
    change d ∣ b
    simpa only [add_mul, one_mul, add_sub_cancel_left] using dvd_sub h₂ h₁

/-- On a positive-width window with d*g-aligned endpoints, the whole
family of added speeds c i * g is simultaneously clear at a nonnegative
time if no pairwise lcm of multipliers is divisible by d. -/
theorem many_grid_endpoints {ι : Type*} (d : ℤ) (hd : 2 ≤ d)
    (g L R : ℝ) (hg : 0 < g) (hL : 0 ≤ L) (hLR : L < R) (c : ι → ℤ)
    (hlcm : ∀ i j, ¬d ∣ (Int.lcm (c i) (c j) : ℤ))
    (left_grid : ∃ k : ℤ, (d:ℝ)*g*L=k) (right_grid : ∃ k : ℤ, (d:ℝ)*g*R=k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ∈ Set.Icc L R ∧
      ∀ i, ∀ z : ℤ, 1/(d:ℝ) ≤ |((c i:ℝ)*g)*t-z| := by
  obtain ⟨k,hk⟩ := left_grid
  obtain ⟨l,hl⟩ := right_grid
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpos := mul_pos hd' hg
  have hkl : k < l := by
    exact_mod_cast (show (k:ℝ) < l by rw [←hk,←hl]; exact mul_lt_mul_of_pos_left hLR hpos)
  obtain ⟨a,ha,ha'⟩ := consecutive_numerators c d k hlcm
  let t := (a:ℝ)/((d:ℝ)*g)
  have htL : L ≤ t := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm, hk]
    exact_mod_cast (show k ≤ a by omega)
  have htR : t ≤ R := by
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm, hl]
    exact_mod_cast (show a ≤ l by omega)
  refine ⟨t,hL.trans htL,⟨htL,htR⟩,?_⟩
  intro i z
  have hne : a*c i-d*z ≠ 0 := by
    intro hz
    exact ha' i ⟨z,by omega⟩
  have h₁ : 1 ≤ |a*c i-d*z| := by have := abs_pos.mpr hne; omega
  have h₁' : (1:ℝ) ≤ |(a:ℝ)*(c i:ℝ)-(d:ℝ)*z| := by exact_mod_cast h₁
  have he : (c i:ℝ)*g*t-z = ((a:ℝ)*(c i:ℝ)-(d:ℝ)*z)/d := by
    dsimp [t]
    field_simp
  rw [he,abs_div,abs_of_pos hd']
  exact div_le_div_of_nonneg_right h₁' hd'.le

#print axioms consecutive_numerators
#print axioms many_grid_endpoints

end LonelyRunner.EndpointDivisibility
