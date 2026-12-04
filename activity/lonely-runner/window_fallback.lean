import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! On a closed time window, fix one integer lift for each retained speed.
If an added speed has a good band that intersects the window but does
not contain it, there is a successful pair grid involving that speed. -/

namespace LonelyRunner.Window

private theorem grid_between {s V δ L R A B : ℝ} {n k : ℤ}
    (hq : 0 < V+s) (hV : 0 ≤ V) (hLA : L ≤ A) (hBR : B ≤ R)
    (hfA : (k:ℝ)+δ ≤ A*V) (hfB : B*V ≤ k+1-δ)
    (ha : A*(V+s) ≤ (k+n+1:ℤ)) (hb : ((k+n+1:ℤ):ℝ) ≤ B*(V+s)) :
    ∃ a : ℤ, let t := (a:ℝ)/(V+s)
             t ∈ Set.Icc L R ∧ t*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ) := by
  let t := ((k+n+1:ℤ):ℝ)/(V+s)
  have hA : A ≤ t := (le_div_iff₀ hq).mpr ha
  have hB : t ≤ B := (div_le_iff₀ hq).mpr hb
  exact ⟨k+n+1, ⟨hLA.trans hA,hB.trans hBR⟩,
    hfA.trans (mul_le_mul_of_nonneg_right hA hV),
    (mul_le_mul_of_nonneg_right hB hV).trans hfB⟩

/-- If the fast band meets the slow window, it either covers that window
or contains a grid time from an incident pair inside the window. The two
endpoint assumptions say exactly how the core window begins and ends. -/
theorem cover_or_pair {ι : Type*} (v : ι → ℝ) (n : ι → ℤ) (V δ L R : ℝ)
    (k : ℤ) (hV : 0 < V) (hv : ∀ i, 0 < v i)
    (hslow : ∀ t ∈ Set.Icc L R, ∀ i,
      t*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ))
    (hL : ∃ i, L*v i = (n i:ℝ)+δ)
    (hR : ∃ i, R*v i = (n i:ℝ)+1-δ)
    (hmeet : ∃ t ∈ Set.Icc L R, t*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ)) :
    (∀ p ∈ Set.Icc L R, p*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ)) ∨
    ∃ (i : ι) (a : ℤ), let t := (a:ℝ)/(V+v i)
                  t ∈ Set.Icc L R ∧ t*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ) := by
  obtain ⟨t,ht,hft⟩ := hmeet
  let l := ((k:ℝ)+δ)/V
  let r := ((k:ℝ)+1-δ)/V
  have hl : l ≤ t := (div_le_iff₀ hV).mpr hft.1
  have hr : t ≤ r := (le_div_iff₀ hV).mpr hft.2
  have hle : l*V = (k:ℝ)+δ := div_mul_cancel₀ _ hV.ne'
  have hre : r*V = (k:ℝ)+1-δ := div_mul_cancel₀ _ hV.ne'
  let A := max L l
  let B := min R r
  have hAt : A ≤ t := max_le ht.1 hl
  have htB : t ≤ B := le_min ht.2 hr
  have hLA : L ≤ A := le_max_left _ _
  have hBR : B ≤ R := min_le_left _ _
  have hAw : A ∈ Set.Icc L R := ⟨hLA,hAt.trans ht.2⟩
  have hBw : B ∈ Set.Icc L R := ⟨ht.1.trans htB,hBR⟩
  have hfA : (k:ℝ)+δ ≤ A*V := by
    rw [← hle]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hV.le
  have hfB : B*V ≤ (k:ℝ)+1-δ := by
    rw [← hre]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hV.le
  have rescue (i : ι) (h₁ : A*V+A*v i ≤ (k:ℝ)+n i+1)
      (h₂ : (k:ℝ)+n i+1 ≤ B*V+B*v i) :
      ∃ a : ℤ, let t := (a:ℝ)/(V+v i)
               t ∈ Set.Icc L R ∧ t*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ) := by
    apply grid_between (n:=n i) (add_pos hV (hv i)) hV.le hLA hBR hfA hfB
    · push_cast; linarith
    · push_cast; linarith
  by_cases hleft : L ≤ l
  · right
    have hAeq : A=l := max_eq_right hleft
    obtain ⟨i,hi⟩ := hR
    refine ⟨i,rescue i ?_ ?_⟩
    · linarith [(hslow A hAw i).2, show A*V=(k:ℝ)+δ by rwa [hAeq]]
    · by_cases hright : R ≤ r
      · have hBeq : B=R := min_eq_left hright
        have hsB : B*v i = (n i:ℝ)+1-δ := by rwa [hBeq]
        have hf : (k:ℝ)+δ ≤ B*V := hfA.trans (mul_le_mul_of_nonneg_right (hAt.trans htB) hV.le)
        linarith
      · have hBeq : B=r := min_eq_right (le_of_not_ge hright)
        linarith [(hslow B hBw i).1, show B*V=(k:ℝ)+1-δ by rwa [hBeq]]
  · by_cases hright : r ≤ R
    · right
      obtain ⟨i,hi⟩ := hL
      have hAeq : A=L := max_eq_left (le_of_not_ge hleft)
      have hBeq : B=r := min_eq_right hright
      refine ⟨i,rescue i ?_ ?_⟩
      · have hsA : A*v i=(n i:ℝ)+δ := by rwa [hAeq]
        have hf : A*V ≤ (k:ℝ)+1-δ :=
          (mul_le_mul_of_nonneg_right (hAt.trans htB) hV.le).trans hfB
        linarith
      · linarith [(hslow B hBw i).1, show B*V=(k:ℝ)+1-δ by rwa [hBeq]]
    · left
      intro p hp
      exact ⟨(div_le_iff₀ hV).mp ((le_of_not_ge hleft).trans hp.1),
        (le_div_iff₀ hV).mp (hp.2.trans (le_of_not_ge hright))⟩

/-- A window for finitely many positive speeds is one intersection of good
bands, with one integer lift n i per speed. If any time in the window
works for the added speed, either an arbitrarily prescribed representative
p works for its same band, or a pair-sum grid works within the window. -/
theorem representative_or_pair {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (n : ι → ℤ) (V δ p : ℝ) (k : ℤ) (hV : 0 < V)
    (hv : ∀ i, 0 < v i)
    (hp : ∀ i, p*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ))
    (hgood : ∃ t : ℝ, (∀ i, t*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ)) ∧
                      t*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ)) :
    p*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ) ∨
    ∃ (i : ι) (a : ℤ), let t := (a:ℝ)/(V+v i)
        (∀ j, t*v j ∈ Set.Icc ((n j:ℝ)+δ) (n j+1-δ)) ∧
        t*V ∈ Set.Icc ((k:ℝ)+δ) (k+1-δ) := by
  classical
  let left (i : ι) := ((n i:ℝ)+δ)/v i
  let right (i : ι) := ((n i:ℝ)+1-δ)/v i
  obtain ⟨iL,_,hL⟩ := Finset.univ.exists_max_image left ⟨Classical.ofNonempty,Finset.mem_univ _⟩
  obtain ⟨iR,_,hR⟩ := Finset.univ.exists_min_image right ⟨Classical.ofNonempty,Finset.mem_univ _⟩
  have hmem (t : ℝ) :
      t ∈ Set.Icc (left iL) (right iR) ↔
        ∀ j, t*v j ∈ Set.Icc ((n j:ℝ)+δ) (n j+1-δ) := by
    constructor
    · intro ht j
      exact ⟨(div_le_iff₀ (hv j)).mp ((hL j (Finset.mem_univ j)).trans ht.1),
        (le_div_iff₀ (hv j)).mp (ht.2.trans (hR j (Finset.mem_univ j)))⟩
    · intro ht
      exact ⟨(div_le_iff₀ (hv iL)).mpr (ht iL).1,
        (le_div_iff₀ (hv iR)).mpr (ht iR).2⟩
  obtain ⟨t,ht,hf⟩ := hgood
  rcases cover_or_pair v n V δ (left iL) (right iR) k hV hv
      (fun t ht => (hmem t).mp ht)
      ⟨iL,div_mul_cancel₀ _ (hv iL).ne'⟩ ⟨iR,div_mul_cancel₀ _ (hv iR).ne'⟩
      ⟨t,(hmem t).mpr ht,hf⟩ with h | ⟨i,a,hw,hf'⟩
  · exact Or.inl (h p ((hmem p).mpr hp))
  · exact Or.inr ⟨i,a,(hmem _).mp hw,hf'⟩

/-- The speeds that attain the two endpoints give an explicit
representative inside their window. When they are the same index, any
other speed can serve as the second member instead. -/
theorem endpoint_pair {ι : Type*} [Nontrivial ι] (v : ι → ℝ) (n : ι → ℤ)
    (δ L R : ℝ) (hLR : L ≤ R) (hv : ∀ i, 0 < v i)
    (iL iR : ι) (hL : L*v iL = (n iL:ℝ)+δ)
    (hR : R*v iR = (n iR:ℝ)+1-δ)
    (hslow : ∀ t ∈ Set.Icc L R, ∀ i,
       t*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ)) :
    ∃ j : ι, j ≠ iL ∧ (iL ≠ iR → j=iR) ∧
       (((n iL+n j+1:ℤ):ℝ)/(v iL+v j)) ∈ Set.Icc L R := by
  obtain ⟨j,hj,hchoice,hupper⟩ : ∃ j : ι, j ≠ iL ∧ (iL ≠ iR → j=iR) ∧
      (n iL:ℝ)+n j+1 ≤ R*(v iL+v j) := by
    by_cases h : iL=iR
    · obtain ⟨j,hj⟩ := exists_ne iL
      rw [← h] at hR
      refine ⟨j,hj,by simp [h],?_⟩
      linarith [(hslow R ⟨hLR,le_rfl⟩ j).1]
    · refine ⟨iR,Ne.symm h,fun _ => rfl,?_⟩
      linarith [(hslow R ⟨hLR,le_rfl⟩ iL).1]
  refine ⟨j,hj,hchoice,(le_div_iff₀ (add_pos (hv iL) (hv j))).mpr ?_,
    (div_le_iff₀ (add_pos (hv iL) (hv j))).mpr ?_⟩
  · push_cast
    linarith [(hslow L ⟨le_rfl,hLR⟩ j).2]
  · push_cast
    exact hupper

#print axioms cover_or_pair
#print axioms representative_or_pair
#print axioms endpoint_pair

/-- A surviving fast phase lies strictly between the reflected endpoint
phases at every time. Thus the fastest runner never lowers the pointwise
clearance on the surviving component. -/
theorem reflected_phase_bounds (off : ℝ → ℤ) {x y V l r δ t₀ : ℝ} (k : ℤ)
    (hx' : 0 < x) (hy' : 0 < y) (hV : 0 < V)
    (hleft : x*l-off x = δ) (hright : y*r-off y = 1-δ)
    (ht : t₀ ∈ Set.Icc l r) (hgood : δ ≤ V*t₀-k ∧ V*t₀-k ≤ 1-δ)
    (hnoX : ∀ a : ℤ, (a : ℝ)/(V+x) ∉ Set.Icc l r)
    (hnoY : ∀ a : ℤ, (a : ℝ)/(V+y) ∉ Set.Icc l r) :
    ∀ t ∈ Set.Icc l r, 1-(y*t-off y) < V*t-k ∧ V*t-k < 1-(x*t-off x) := by
  have hVx : 0 < V+x := add_pos hV hx'
  have hVy : 0 < V+y := add_pos hV hy'
  have hlV := mul_le_mul_of_nonneg_left ht.1 hV.le
  have hrV := mul_le_mul_of_nonneg_left ht.2 hV.le
  have ha : l ≤ ((k + off x + 1 : ℤ) : ℝ)/(V+x) := by
    apply (le_div_iff₀ hVx).2
    push_cast
    nlinarith [hgood.2]
  have hb : ((k + off y + 1 : ℤ) : ℝ)/(V+y) ≤ r := by
    apply (div_le_iff₀ hVy).2
    push_cast
    nlinarith [hgood.1]
  have hax : r < ((k + off x + 1 : ℤ) : ℝ)/(V+x) :=
    lt_of_not_ge (fun h => hnoX _ ⟨ha,h⟩)
  have hby : ((k + off y + 1 : ℤ) : ℝ)/(V+y) < l :=
    lt_of_not_ge (fun h => hnoY _ ⟨h,hb⟩)
  intro t ht'
  have h₁ := (div_lt_iff₀ hVy).1 (hby.trans_le ht'.1)
  have h₂ := (lt_div_iff₀ hVx).1 (lt_of_le_of_lt ht'.2 hax)
  push_cast at h₁ h₂
  constructor <;> nlinarith

#print axioms reflected_phase_bounds

/-- For any chosen retained subset, the full intersection of good bands
equals the retained intersection whenever it is nonempty and no
successful distinct pair touches an omitted speed. -/
theorem window_of_retained {ι : Type*} [Fintype ι] [Nontrivial ι]
    (v : ι → ℝ) (n : ι → ℤ) (δ : ℝ) (keep : Set ι) (hv : ∀ i, 0 < v i)
    (hmeet : ∃ t : ℝ, ∀ i, t*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ))
    (hno : ∀ i j : ι, i ≠ j → (i ∉ keep ∨ j ∉ keep) → ∀ a : ℤ,
      ¬∀ s : ι, (a:ℝ)/(v i+v j)*v s ∈ Set.Icc ((n s:ℝ)+δ) (n s+1-δ)) :
    ∀ p : ℝ, (∀ i ∈ keep, p*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ)) ↔
             (∀ i, p*v i ∈ Set.Icc ((n i:ℝ)+δ) (n i+1-δ)) := by
  classical
  let left (i : ι) := ((n i:ℝ)+δ)/v i
  let right (i : ι) := ((n i:ℝ)+1-δ)/v i
  obtain ⟨iL,_,hL⟩ := Finset.univ.exists_max_image left ⟨Classical.ofNonempty,Finset.mem_univ _⟩
  obtain ⟨iR,_,hR⟩ := Finset.univ.exists_min_image right ⟨Classical.ofNonempty,Finset.mem_univ _⟩
  have hmem (t : ℝ) :
      t ∈ Set.Icc (left iL) (right iR) ↔
        ∀ j, t*v j ∈ Set.Icc ((n j:ℝ)+δ) (n j+1-δ) := by
    constructor
    · intro ht j
      exact ⟨(div_le_iff₀ (hv j)).mp ((hL j (Finset.mem_univ j)).trans ht.1),
        (le_div_iff₀ (hv j)).mp (ht.2.trans (hR j (Finset.mem_univ j)))⟩
    · intro ht
      exact ⟨(div_le_iff₀ (hv iL)).mpr (ht iL).1,
        (le_div_iff₀ (hv iR)).mpr (ht iR).2⟩
  obtain ⟨t,ht⟩ := hmeet
  have ht' := (hmem t).mpr ht
  obtain ⟨j,hj,hchoice,hgrid⟩ := endpoint_pair v n δ (left iL) (right iR)
      (ht'.1.trans ht'.2) hv iL iR (div_mul_cancel₀ _ (hv iL).ne')
      (div_mul_cancel₀ _ (hv iR).ne') (fun p hp => (hmem p).mp hp)
  have hboth : iL ∈ keep ∧ j ∈ keep := by
    by_contra! h
    exact hno iL j (Ne.symm hj) (or_iff_not_imp_left.mpr (by simpa using h))
      (n iL+n j+1) ((hmem _).mp hgrid)
  have hkeepR : iR ∈ keep := by
    by_cases h : iL=iR
    · simpa [← h] using hboth.1
    · simpa [← hchoice h] using hboth.2
  intro p
  refine ⟨fun hp => (hmem p).mp ?_, fun hp i _ => hp i⟩
  exact ⟨(div_le_iff₀ (hv iL)).mpr (hp iL hboth.1).1,
    (le_div_iff₀ (hv iR)).mpr (hp iR hkeepR).2⟩

#print axioms window_of_retained

/-- The closed portion of a nonnegative lap at clearance δ. -/
def lapBand (k : ℕ) (δ : ℝ) : Set ℝ := Set.Icc ((k : ℝ)+δ) (k+1-δ)

def fullWitness {ι : Type*} (v : ι → ℝ) (V δ : ℝ) : Prop :=
  ∃ (t : ℝ) (n : ι → ℕ) (k : ℕ), 0 ≤ t ∧
    (∀ i, t*v i ∈ lapBand (n i) δ) ∧ t*V ∈ lapBand k δ

def fastestGridWitness {ι : Type*} (v : ι → ℝ) (V δ : ℝ) : Prop :=
  ∃ (i : ι) (a : ℤ) (n : ι → ℕ) (k : ℕ), let t := (a : ℝ)/(V+v i)
    0 ≤ t ∧ (∀ j, t*v j ∈ lapBand (n j) δ) ∧ t*V ∈ lapBand k δ

def survivingWindow {ι : Type*} (v : ι → ℝ) (V δ : ℝ) : Prop :=
  ∃ (n : ι → ℕ) (k : ℕ),
    (∃ t : ℝ, 0 ≤ t ∧ ∀ i, t*v i ∈ lapBand (n i) δ) ∧
    ∀ t : ℝ, 0 ≤ t → (∀ i, t*v i ∈ lapBand (n i) δ) → t*V ∈ lapBand k δ

/-- Pointwise equivalence. A general proof of the right side would prove
existence of a full witness. A single-point window is allowed, and an
empty window cannot satisfy the nonemptiness clause. -/
theorem fullWitness_iff_survival_after_failure {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (V δ : ℝ) (hv : ∀ i, 0 < v i) (hV : 0 < V) (hδ : 0 ≤ δ) :
    fullWitness v V δ ↔ (¬ fastestGridWitness v V δ → survivingWindow v V δ) := by
  classical
  constructor
  · rintro ⟨t,n,k,ht,hs,hf⟩ hfail
    refine ⟨n,k,⟨t,ht,hs⟩,?_⟩
    intro p _ hp
    have h := representative_or_pair v (fun i => (n i : ℤ)) V δ p k hV hv
      (by simpa [lapBand] using hp)
      ⟨t, by simpa [lapBand] using hs, by simpa [lapBand] using hf⟩
    rcases h with h | ⟨i,a,hslow,hfast⟩
    · simpa [lapBand] using h
    · let u := (a : ℝ)/(V+v i)
      have slow : ∀ j, u*v j ∈ lapBand (n j) δ := by simpa [lapBand,u] using hslow
      have fast : u*V ∈ lapBand k δ := by simpa [lapBand,u] using hfast
      have hprod : 0 ≤ u*V := (add_nonneg (Nat.cast_nonneg k) hδ).trans fast.1
      have hu := nonneg_of_mul_nonneg_left hprod hV
      exact (hfail ⟨i,a,n,k,hu,slow,fast⟩).elim
  · intro h
    by_cases hg : fastestGridWitness v V δ
    · obtain ⟨i,a,n,k,ht,hs,hf⟩ := hg
      exact ⟨(a : ℝ)/(V+v i),n,k,ht,hs,hf⟩
    · obtain ⟨n,k,⟨t,ht,hs⟩,hwin⟩ := h hg
      exact ⟨t,n,k,ht,hs,hwin t ht hs⟩

#print axioms fullWitness_iff_survival_after_failure

end LonelyRunner.Window
