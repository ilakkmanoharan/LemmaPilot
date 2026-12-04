import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nearest-integer distance on the unit circle under multiplication by
an integer b≥2. For δ≤1/(b+1), a nonintegral point escapes the strict
δ-neighborhood of 0 in finitely many iterates. -/

namespace LonelyRunner.OrbitEscape

noncomputable def radius (x : ℝ) : ℝ := |x - round x|

theorem radius_le (x : ℝ) (z : ℤ) : radius x ≤ |x-z| := round_le x z

private theorem bad_step (b : ℕ) (δ x : ℝ) (hb : 2 ≤ b)
    (hδ : ((b:ℝ)+1)*δ ≤ 1) (hx : radius x < δ) (hy : radius (b*x) < δ) :
    radius (b*x) = b*radius x := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hy
  let n := round ((b:ℝ)*x) - (b:ℤ)*round x
  have h₁ : (-1:ℝ) < (n:ℝ) := by
    dsimp [n]
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hx₁ hb']
  have h₂ : (n:ℝ) < (1:ℝ) := by
    dsimp [n]
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hx₂ hb']
  have hn₁ : -1 < n := by exact_mod_cast h₁
  have hn₂ : n < 1 := by exact_mod_cast h₂
  have hn : n=0 := by omega
  have hround : round ((b:ℝ)*x) = (b:ℤ)*round x := by dsimp [n] at hn; omega
  rw [radius, radius, hround]
  push_cast
  rw [←mul_sub,abs_mul,abs_of_pos hb']

/-- If b^k times the initial distance reaches δ, one of the first k+1
tested phases must reach δ itself. -/
theorem bounded_escape (b k : ℕ) (x δ : ℝ) (hb : 2 ≤ b)
    (hδ : ((b:ℝ)+1)*δ ≤ 1) (hk : δ ≤ (b:ℝ)^k*radius x) :
    ∃ j ≤ k, δ ≤ radius ((b:ℝ)^j*x) := by
  by_contra! hbad
  have growth (j : ℕ) (hj : j ≤ k) : radius ((b:ℝ)^j*x) = (b:ℝ)^j*radius x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : (b:ℝ)^(j+1)*x = b*((b:ℝ)^j*x) := by rw [pow_succ]; ring
      rw [he,bad_step b δ _ hb hδ (hbad j (by omega)) (he ▸ hbad (j+1) hj),
        ih (by omega),pow_succ]
      ring
  exact (hbad k le_rfl).not_ge (by rwa [growth k le_rfl])

/-- For any nonintegral starting phase the orbit eventually clears.
Only the added speed needs the nonintegrality hypothesis. -/
theorem escape (b : ℕ) (x δ : ℝ) (hb : 2 ≤ b)
    (hδ : ((b:ℝ)+1)*δ ≤ 1) (hx : ∀ z : ℤ, x ≠ z) :
    ∃ j : ℕ, δ ≤ radius ((b:ℝ)^j*x) := by
  have hr : 0 < radius x := abs_pos.mpr (sub_ne_zero.mpr (hx (round x)))
  obtain ⟨k,hk'⟩ := exists_nat_gt (δ/radius x)
  have hp : (k:ℝ) < (b:ℝ)^k := by exact_mod_cast (Nat.lt_pow_self (show 1 < b by omega) : k < b^k)
  have hk := hk'.trans hp
  obtain ⟨j,_,hj⟩ := bounded_escape b k x δ hb hδ ((div_lt_iff₀ hr).mp hk).le
  exact ⟨j,hj⟩

/-- Doubling-orbit certificate for an arbitrary (possibly infinite) set
of retained real speeds, with a nonnegative time on the original orbit. -/
theorem doubling_witness (S : Set ℝ) (t₀ V δ : ℝ) (ht : 0 ≤ t₀)
    (hδ : δ ≤ 1/3) (hV : ∀ z : ℤ, V*t₀ ≠ z)
    (hS : ∀ j : ℕ, ∀ v ∈ S, δ ≤ radius (v*(2^j*t₀))) :
    ∃ j : ℕ, 0 ≤ (2:ℝ)^j*t₀ ∧
      ∀ v ∈ insert V S, ∀ z : ℤ, δ ≤ |v*(2^j*t₀)-z| := by
  obtain ⟨j,hj⟩ := escape 2 (V*t₀) δ (by decide) (by norm_num; linarith) hV
  refine ⟨j, mul_nonneg (by positivity) ht, ?_⟩
  intro v hv z
  apply le_trans _ (radius_le _ z)
  rcases Set.mem_insert_iff.mp hv with h | h
  · subst v
    simpa [mul_left_comm] using hj
  · exact hS j v h

#print axioms bounded_escape
#print axioms escape
#print axioms doubling_witness

private abbrev numeratorClass (r : ℕ) := r=6 ∨ r=4 ∨ r=7 ∨ r=9
private abbrev slowerSpeed (s : ℕ) := s=1 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7

private theorem orbit_class (j : ℕ) : numeratorClass ((5^j*6)%13) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 5^(j+1)*6=5*(5^j*6) by rw [pow_succ]; ring,Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private theorem orbit_table : ∀ r s : Fin 13, numeratorClass r.val → slowerSpeed s.val →
    2 ≤ min ((r.val*s.val)%13) (13-(r.val*s.val)%13) := by decide

/-- On the six-speed counterexample to fastest-pair selection, the
slower speeds clear on the whole orbit of 6/13 under multiplication by 5. -/
theorem five_orbit_slower (j s : ℕ) (hs : s=1 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7) :
    2/13 ≤ radius ((s:ℝ)*(5^j*(6/13))) := by
  have hs13 : s < 13 := by omega
  let m := 5^j*6*s
  have hres : m%13 = (((5^j*6)%13)*s)%13 := by
    dsimp [m]
    rw [Nat.mod_mul_mod]
  have h := orbit_table ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨s,hs13⟩ (orbit_class j) hs
  change 2 ≤ min ((((5^j*6)%13)*s)%13) (13-(((5^j*6)%13)*s)%13) at h
  rw [← hres] at h
  have he : (s:ℝ)*(5^j*(6/13)) = (m:ℝ)/(13:ℕ) := by
    dsimp [m]
    push_cast
    ring
  rw [he,radius,abs_sub_round_div_natCast_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

/-- Speed 11 fails at the seed 6/13 but clears at its next orbital time. -/
theorem five_orbit_added :
    radius (11*(6/13)) = 1/13 ∧ radius (11*(5*(6/13))) = 5/13 := by
  constructor
  · rw [show (11:ℝ)*(6/13) = ((66:ℕ):ℝ)/(13:ℕ) by norm_num,
      radius,abs_sub_round_div_natCast_eq]
    norm_num
  · rw [show (11:ℝ)*(5*(6/13)) = ((330:ℕ):ℝ)/(13:ℕ) by norm_num,
      radius,abs_sub_round_div_natCast_eq]
    norm_num

#print axioms five_orbit_slower
#print axioms five_orbit_added

end LonelyRunner.OrbitEscape
