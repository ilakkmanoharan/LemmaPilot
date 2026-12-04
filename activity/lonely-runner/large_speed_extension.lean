import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LonelyRunner.LargeSpeedSlack

private theorem shift_loss (a b v : ℝ) (z : ℤ) (hv : 0 ≤ v) :
    |a*v-z| ≤ |a-b| * v+ |b*v-z| := by
  calc
    _ = |(a-b)*v+(b*v-z)| := by congr 1; ring
    _ ≤ |(a-b)*v| + |b*v-z| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_of_nonneg hv]

private theorem point_above (n : ℤ) (g : ℝ) (hg : g < 1/2) (z : ℤ) :
    g ≤ |(n:ℝ)+g-z| := by
  by_cases h : z ≤ n
  · have hh : (z:ℝ) ≤ n := by exact_mod_cast h
    linarith [le_abs_self ((n:ℝ)+g-z)]
  · have hh : (n:ℝ)+1 ≤ z := by exact_mod_cast (show n+1≤z by omega)
    linarith [neg_le_abs ((n:ℝ)+g-z)]

/-- Within a phase displacement less than G, an open distance above δ
is attained if G>δ and δ<1/2. The time shift may go in either direction. -/
private theorem escape (x δ G : ℝ) (hδ : 0≤δ) (hhalf : δ<1/2) (hG : δ<G) :
    ∃ y g : ℝ, |y-x|<G ∧ δ<g ∧ ∀ z : ℤ, g≤ |y-z| := by
  let g := (δ+min G (1/2))/2
  have hmin : δ<min G (1/2) := lt_min hG hhalf
  have hlow : δ<g := by dsimp [g]; linarith
  have htop : g<min G (1/2) := by dsimp [g]; linarith
  have hgg : g<G := htop.trans_le (min_le_left _ _)
  have hg2 : g<1/2 := htop.trans_le (min_le_right _ _)
  by_cases hx : ∀ z : ℤ, g≤ |x-z|
  · exact ⟨x,g,by simp; linarith,hlow,hx⟩
  push Not at hx
  obtain ⟨n,hn⟩ := hx
  have hh := abs_lt.mp hn
  by_cases h : (n:ℝ)≤x
  · refine ⟨n+g,g,abs_lt.mpr ⟨by linarith,by linarith⟩,hlow,point_above n g hg2⟩
  · refine ⟨n-g,g,abs_lt.mpr ⟨by linarith,by linarith⟩,hlow,?_⟩
    intro z
    have hp := point_above (-n) g hg2 (-z)
    rwa [Int.cast_neg,Int.cast_neg,show -(n:ℝ)+g- -(z:ℝ) = -((n:ℝ)-g-z) by ring,abs_neg] at hp

/-- If a nonempty core bounded by M has clearance c at t₀, an added
speed V≥M preserves a positive-length interval above δ once
(c−δ)V>δM and 0≤δ<min(c,1/2). This uses both sides of the core window. -/
theorem extend {ι : Type*} [Nonempty ι] (v : ι → ℝ) (M V c δ t₀ : ℝ)
    (hM : 0<M) (hV : M≤V) (hv : ∀ i, 0≤v i ∧ v i≤M)
    (hδ : 0≤δ) (hhalf : δ<1/2) (hc : δ<c) (ht : 0≤t₀)
    (hclear : ∀ i (z : ℤ), c≤ |t₀*v i-z|) (hsep : δ*M<(c-δ)*V) :
    ∃ L R : ℝ, 0≤L ∧ L<R ∧ ∀ t ∈ Set.Icc L R,
      (∀ i (z : ℤ), δ< |t*v i-z|) ∧ ∀ z : ℤ, δ< |t*V-z| := by
  let r := (c-δ)/M
  have hr : 0<r := div_pos (sub_pos.mpr hc) hM
  have hrM : r*M=c-δ := div_mul_cancel₀ _ hM.ne'
  have hVpos : 0<V := hM.trans_le hV
  have hrV : δ<r*V := by
    apply (lt_of_mul_lt_mul_right (a:=M) ?_ hM.le)
    calc
      δ*M < (c-δ)*V := hsep
      _ = r*V*M := by rw [← hrM]; ring
  obtain ⟨y,g,hy,hg,hyg⟩ := escape (t₀*V) δ (r*V) hδ hhalf hrV
  let T := y/V
  have hTV : T*V = y := div_mul_cancel₀ _ hVpos.ne'
  have hd : |T-t₀|<r := by
    apply (lt_of_mul_lt_mul_right (a:=V) ?_ hVpos.le)
    rw [←abs_of_pos hVpos, ←abs_mul]
    rw [abs_of_pos hVpos,sub_mul,hTV]
    exact hy
  have hT : 0≤T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h₀ := hclear i 0
    rw [Int.cast_zero,sub_zero,abs_of_nonneg (mul_nonneg ht (hv i).1)] at h₀
    have htr : r ≤ t₀ := by
      apply le_of_mul_le_mul_right (a:=M) ?_ hM
      rw [hrM]
      linarith [mul_le_mul_of_nonneg_left (hv i).2 ht]
    have := abs_lt.mp hd
    linarith
  let c' := c-|T-t₀| * M
  have hc' : δ<c' := by
    dsimp [c']
    have hh := mul_lt_mul_of_pos_right hd hM
    linarith
  have hcore (i : ι) (z : ℤ) : c'≤ |T*v i-z| := by
    have h := shift_loss t₀ T (v i) z (hv i).1
    rw [abs_sub_comm t₀ T] at h
    dsimp [c']
    linarith only [h,hclear i z,mul_le_mul_of_nonneg_left (hv i).2 (abs_nonneg (T-t₀))]
  let d := min c' g
  have hd' : δ<d := lt_min hc' hg
  have hbase (w : ℝ) (hw : (∃ i, w=v i) ∨ w=V) :
      0≤w ∧ w≤V ∧ ∀ z : ℤ, d≤ |T*w-z| := by
    rcases hw with ⟨i,rfl⟩ | rfl
    · exact ⟨(hv i).1,(hv i).2.trans hV,fun z => (min_le_left c' g).trans (hcore i z)⟩
    · exact ⟨hVpos.le,le_rfl,fun z => (min_le_right c' g).trans (hTV ▸ hyg z)⟩
  let ε := (d-δ)/(2*V)
  have hε : 0<ε := div_pos (sub_pos.mpr hd') (by positivity)
  have hεV : ε*(2*V)=d-δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨T,T+ε,hT,by linarith,?_⟩
  intro t hm
  have hadd (w : ℝ) (hw : (∃ i, w=v i) ∨ w=V) (z : ℤ) : δ< |t*w-z| := by
    have ⟨hw₀,hwV,hwc⟩ := hbase w hw
    have hdist : |T-t|≤ε := by rw [abs_of_nonpos (sub_nonpos.mpr hm.1)]; linarith [hm.2]
    have htri := shift_loss T t w z hw₀
    have hstep := mul_le_mul hdist hwV hw₀ hε.le
    nlinarith only [hstep,htri,hwc z,hd',hεV]
  exact ⟨fun i z => hadd _ (Or.inl ⟨i,rfl⟩) z,fun z => hadd _ (Or.inr rfl) z⟩

/-- At the thresholds 1/15 and 1/17 the speed cutoff is V>15M/2. -/
theorem fifteen_to_seventeen {ι : Type*} [Nonempty ι] (v : ι → ℝ) (M V t₀ : ℝ)
    (hM : 0<M) (hv : ∀ i, 0≤v i ∧ v i≤M)
    (ht : 0≤t₀) (hclear : ∀ i (z : ℤ), 1/15 ≤ |t₀*v i-z|)
    (hsep : 15*M<2*V) :
    ∃ L R : ℝ, 0≤L ∧ L<R ∧ ∀ t ∈ Set.Icc L R,
      (∀ i (z : ℤ), 1/17 < |t*v i-z|) ∧ ∀ z : ℤ, 1/17 < |t*V-z| := by
  apply extend v M V (1/15) (1/17) t₀ hM (by linarith) hv (by norm_num)
    (by norm_num) (by norm_num) ht hclear
  linarith

#print axioms extend
#print axioms fifteen_to_seventeen

end LonelyRunner.LargeSpeedSlack
