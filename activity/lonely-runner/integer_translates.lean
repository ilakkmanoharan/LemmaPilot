import translated_window
import window_fallback

/-! Integer shifts preserve every slower phase. For a reduced rational
added speed they can also place that phase near the half lap. -/

namespace LonelyRunner.IntegerTranslates

open LonelyRunner.Window

/-- Shifting time by k changes the lap number of speed u by exactly ku. -/
theorem translated_lap_iff (t δ : ℝ) (n k u : ℕ) :
    (t+k)*u ∈ lapBand (n+k*u) δ ↔ t*u ∈ lapBand n δ := by
  unfold lapBand
  simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_mul, add_mul]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem lap_of_distance {x δ : ℝ} (hx : 0 ≤ x)
    (h : ∀ z : ℤ, δ ≤ |x-z|) : ∃ n : ℕ, x ∈ lapBand n δ := by
  let l := ⌊x⌋
  have hl : 0 ≤ l := Int.floor_nonneg.mpr hx
  have hc : (l.toNat:ℝ)=(l:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hl)
  have h₁ := h l
  have h₂ := h (l+1)
  have hlow : (l:ℝ) ≤ x := Int.floor_le x
  have hhi : x < (l:ℝ)+1 := Int.lt_floor_add_one x
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)] at h₁
  push_cast at h₂
  rw [abs_of_nonpos (by linarith : x-((l:ℝ)+1)≤0)] at h₂
  refine ⟨l.toNat,?_⟩
  change (l.toNat:ℝ)+δ ≤ x ∧ x ≤ (l.toNat:ℝ)+1-δ
  rw [hc]
  constructor <;> linarith

/-- Every specified nonempty slower lap window has a translate by fewer
than Q integer time units that contains a full witness. If all pairs
containing the added speed fail, every point of that same translated
window clears the added speed in a single lap. -/
theorem translate_window {ι : Type*} [Fintype ι] [Nonempty ι]
    (v n : ι → ℕ) (P Q : ℤ) (δ t₀ : ℝ)
    (hv : ∀ i, 0 < v i) (hP : 0 < P) (hQ : 0 < Q) (hc : Int.gcd P Q = 1)
    (hδ : 0 ≤ δ) (hbound : δ ≤ ((Q:ℝ)-1)/(2*Q)) (ht : 0 ≤ t₀)
    (hslow : ∀ i, t₀*v i ∈ lapBand (n i) δ) :
    let V := (P:ℝ)/Q
    ∃ k l : ℕ, (k:ℤ) < Q ∧
      (∀ i, (t₀+k)*v i ∈ lapBand (n i+k*v i) δ) ∧
      (t₀+k)*V ∈ lapBand l δ ∧
      (¬fastestGridWitness (fun i => (v i:ℝ)) V δ →
        ∀ t : ℝ, (∀ i, t*v i ∈ lapBand (n i+k*v i) δ) → t*V ∈ lapBand l δ) := by
  let V := (P:ℝ)/Q
  have hV : 0<V := div_pos (by exact_mod_cast hP) (by exact_mod_cast hQ)
  have hv' (i : ι) : (0:ℝ) < v i := by exact_mod_cast hv i
  obtain ⟨j,hj,hjq,hphase⟩ :=
    LonelyRunner.TranslatedWindow.rational_phase_shift P Q (t₀*V) hQ hc
  let k := j.toNat
  have hk : (k:ℤ)=j := Int.toNat_of_nonneg hj
  have hkr : (k:ℝ)=(j:ℝ) := by exact_mod_cast hk
  have hTk : 0 ≤ t₀+(k:ℝ) := add_nonneg ht (Nat.cast_nonneg _)
  have hclear (z : ℤ) : δ ≤ |(t₀+k)*V-z| := by
    rw [add_mul,hkr]
    simpa only [V,mul_div_assoc] using hbound.trans (hphase z)
  obtain ⟨l,hl⟩ := lap_of_distance (mul_nonneg hTk hV.le) hclear
  let laps (i : ι) := n i+k*v i
  have hnew (i : ι) : (t₀+k)*v i ∈ lapBand (laps i) δ :=
    (translated_lap_iff t₀ δ (n i) k (v i)).mpr (hslow i)
  refine ⟨k,l,by omega,hnew,hl,?_⟩
  intro hfail t hwin
  have h := representative_or_pair (fun i => (v i:ℝ)) (fun i => (laps i:ℤ)) V δ t l hV hv'
    (by simpa only [lapBand,Int.cast_natCast] using hwin)
    ⟨t₀+k, by simpa only [lapBand,Int.cast_natCast] using hnew,
      by simpa only [lapBand,Int.cast_natCast] using hl⟩
  rcases h with hall | ⟨i,a,hs,hf⟩
  · simpa only [lapBand,Int.cast_natCast] using hall
  · let u := (a:ℝ)/(V+v i)
    have hs' : ∀ j, u*v j ∈ lapBand (laps j) δ := by
      simpa only [lapBand,u,Int.cast_natCast] using hs
    have hf' : u*V ∈ lapBand l δ := by
      simpa only [lapBand,u,Int.cast_natCast] using hf
    have hu : 0 ≤ u := nonneg_of_mul_nonneg_left
      ((add_nonneg (Nat.cast_nonneg l) hδ).trans hf'.1) hV
    exact (hfail ⟨i,a,laps,l,hu,hs',hf'⟩).elim

/-- A slow window is the only existence premise here. No special shape
of the positive integer speed set is required. -/
theorem surviving_translate {ι : Type*} [Fintype ι] [Nonempty ι]
    (v n : ι → ℕ) (P Q : ℤ) (δ t₀ : ℝ)
    (hv : ∀ i, 0 < v i) (hP : 0 < P) (hQ : 0 < Q) (hc : Int.gcd P Q = 1)
    (hδ : 0 ≤ δ) (hbound : δ ≤ ((Q:ℝ)-1)/(2*Q)) (ht : 0 ≤ t₀)
    (hslow : ∀ i, t₀*v i ∈ lapBand (n i) δ)
    (hfail : ¬fastestGridWitness (fun i => (v i:ℝ)) ((P:ℝ)/Q) δ) :
    survivingWindow (fun i => (v i:ℝ)) ((P:ℝ)/Q) δ := by
  obtain ⟨k,l,_,hnew,_,hall⟩ :=
    translate_window v n P Q δ t₀ hv hP hQ hc hδ hbound ht hslow
  exact ⟨fun i => n i+k*v i,l,⟨t₀+k,add_nonneg ht (Nat.cast_nonneg _),hnew⟩,
    fun t _ ht' => hall hfail t ht'⟩

#print axioms translated_lap_iff
#print axioms translate_window
#print axioms surviving_translate

end LonelyRunner.IntegerTranslates
