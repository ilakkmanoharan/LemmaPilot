import SatResolutionSlice

namespace SatResolutionPigeonhole

open SatResolutionCache (Literal Clause CNF)
open SatResolutionSlice (PureTrace BoundedReplay)

/-- Row-major variable indices for n+1 pigeons and n holes. -/
def var (n p h : Nat) : Nat := p * n + h

def pigeons (n : Nat) : List Nat := List.range (n + 1)
def holes (n : Nat) : List Nat := List.range n

def positiveClauses (n : Nat) : CNF :=
  (pigeons n).map fun p => (holes n).map fun h => (var n p h, true)

/-- List each pair in increasing pigeon order. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | p :: ps => (ps.map (p, ·)) ++ pairs ps

def collisionClauses (n : Nat) : CNF :=
  (pairs (pigeons n)).flatMap fun (p, q) =>
    (holes n).map fun h => [(var n p h, false), (var n q h, false)]

def formula (n : Nat) : CNF := positiveClauses n ++ collisionClauses n

def size (f : CNF) : Nat := f.length + f.flatten.length

private theorem flatMap_length {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (constant : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
      rw [constant x List.mem_cons_self, ih (fun y hy => constant y (List.mem_cons_of_mem _ hy))]
      omega

private theorem flattened_length {xs : CNF} {k : Nat}
    (constant : ∀ x ∈ xs, x.length = k) : xs.flatten.length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul]
      rw [constant x List.mem_cons_self, ih (fun y hy => constant y (List.mem_cons_of_mem _ hy))]
      omega

theorem inputSize (n : Nat) :
    size (formula n) = (n + 1) * (n + 1) + 3 * ((pairs (pigeons n)).length * n) := by
  have posCount : (positiveClauses n).length = n + 1 := by simp [positiveClauses, pigeons]
  have negCount : (collisionClauses n).length = (pairs (pigeons n)).length * n := by
    apply flatMap_length
    intro x _
    simp [holes]
  have posSize : (positiveClauses n).flatten.length = (positiveClauses n).length * n := by
    apply flattened_length
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp [holes]
  have negSize : (collisionClauses n).flatten.length = (collisionClauses n).length * 2 := by
    apply flattened_length
    intro x hx
    obtain ⟨_, _, inner⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inner
    rfl
  simp only [size, formula, List.length_append, List.flatten_append, posSize, negSize,
    posCount, negCount, Nat.mul_add, Nat.mul_one, Nat.mul_comm 3]
  omega

theorem var_injective_on_holes {n p q h k : Nat}
    (hh : h < n) (hk : k < n) (eq : var n p h = var n q k) : p = q ∧ h = k := by
  have nz : 0 < n := by omega
  have left : var n p h / n = p := by
    rw [var, Nat.mul_comm p n, Nat.mul_add_div nz, Nat.div_eq_of_lt hh, Nat.add_zero]
  have right : var n q k / n = q := by
    rw [var, Nat.mul_comm q n, Nat.mul_add_div nz, Nat.div_eq_of_lt hk, Nat.add_zero]
  have row : p = q := left.symm.trans (eq ▸ right)
  subst q
  exact ⟨rfl, by unfold var at eq; omega⟩

private theorem pair_mem {ps : List Nat} {p q : Nat}
    (hp : p ∈ ps) (hq : q ∈ ps) (different : p ≠ q) :
    (p, q) ∈ pairs ps ∨ (q, p) ∈ pairs ps := by
  induction ps with
  | nil => simp at hp
  | cons x xs ih =>
      have hpSplit := List.mem_cons.mp hp
      have hqSplit := List.mem_cons.mp hq
      rcases hpSplit with rfl | tailP
      · rcases hqSplit with rfl | hq
        · exact False.elim (different rfl)
        · exact .inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      · rcases hqSplit with rfl | hq
        · exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, tailP, rfl⟩)))
        · exact (ih tailP hq).imp
            (fun h => List.mem_append.mpr (.inr h)) (fun h => List.mem_append.mpr (.inr h))

def Satisfies (f : CNF) (assign : Nat → Bool) : Prop :=
  ∀ c ∈ f, ∃ l : Literal, l ∈ c ∧ assign l.1 = l.2

theorem unsatisfiable (n : Nat) (assign : Nat → Bool) : ¬ Satisfies (formula n) assign := by
  classical
  intro sat
  have choiceFor (p : Nat) (hp : p ∈ pigeons n) : ∃ h ∈ holes n, assign (var n p h) = true := by
    have clause : (holes n).map (fun h => (var n p h, true)) ∈ positiveClauses n :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨l, hl, yes⟩ := sat _ (List.mem_append.mpr (.inl clause))
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
    exact ⟨h, hh, yes⟩
  let place (p : Nat) : Nat := if hp : p ∈ pigeons n then (choiceFor p hp).choose else 0
  have occupancy (p : Nat) (hp : p ∈ pigeons n) :
      place p ∈ holes n ∧ assign (var n p (place p)) = true := by
    simpa [place, hp] using (choiceFor p hp).choose_spec
  have conflict (p q h : Nat) (pair : (p, q) ∈ pairs (pigeons n))
      (hh : h ∈ holes n) (yesP : assign (var n p h) = true)
      (yesQ : assign (var n q h) = true) : False := by
    have clause : [(var n p h, false), (var n q h, false)] ∈ collisionClauses n :=
      List.mem_flatMap.mpr ⟨(p, q), pair, List.mem_map.mpr ⟨h, hh, rfl⟩⟩
    obtain ⟨l, hl, yes⟩ := sat _ (List.mem_append.mpr (.inr clause))
    rcases (show l = (var n p h, false) ∨ l = (var n q h, false) from by
      simpa using hl) with rfl | rfl
    · simp [yesP] at yes
    · simp [yesQ] at yes
  have different {p q : Nat} (hp : p ∈ pigeons n) (hq : q ∈ pigeons n)
      (ne : p ≠ q) : place p ≠ place q := by
    intro eq
    obtain ⟨hh, yesP⟩ := occupancy p hp
    have yesQ := (occupancy q hq).2
    rw [← eq] at yesQ
    rcases pair_mem hp hq ne with pair | pair
    · exact conflict p q (place p) pair hh yesP yesQ
    · exact conflict q p (place p) pair hh yesQ yesP
  have nodup : ((pigeons n).map place).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem (R := (· ≠ ·)) (l := pigeons n)
    · exact fun hp hq ne => different hp hq ne
    · exact List.nodup_iff_pairwise_ne.mp List.nodup_range
  have into : (pigeons n).map place ⊆ holes n := by
    intro h hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hh
    exact (occupancy p hp).1
  have impossible := nodup.length_le_of_subset into
  simp [pigeons, holes] at impossible
  omega

/-- Line budget with input clauses counted, for comparison with sources
    that charge both axioms and inference lines. -/
def Budget (ordinary parts : CNF) (footprint : Clause) : Nat :=
  ordinary.length + (parts.length + 1) * 2 ^ footprint.length

def ResolutionLowerBound (n lower : Nat) : Prop :=
  ∀ lines, PureTrace (formula n) lines → [] ∈ lines ++ formula n →
    lower ≤ (formula n).length + lines.length

theorem transfer {n lower : Nat} {ordinary parts lines : CNF} {footprint : Clause}
    (source : ResolutionLowerBound n lower)
    (run : BoundedReplay (formula n) ordinary parts footprint lines)
    (empty : [] ∈ lines ++ formula n) :
    lower - (formula n).length ≤ Budget ordinary parts footprint := by
  obtain ⟨pure, proof, conclusion, upper⟩ := SatResolutionSlice.boundedReplayPure run empty
  have minimum := source pure proof conclusion
  unfold Budget
  omega

/-- The only external premise is the superpolynomial resolution lower bound
    for this encoding. Its statement includes the input clauses in the count. -/
def SuperpolynomialResolution : Prop :=
  ∀ c d : Nat, ∃ n : Nat, ∃ lower : Nat,
    c * (size (formula n) + 1) ^ d < lower ∧ ResolutionLowerBound n lower

/-- Absorb the extra axiom count into one higher polynomial before applying
    the source lower bound. The resulting replay lower bound charges only
    ordinary conclusions and translated lines. -/
theorem superpolynomialReplay (source : SuperpolynomialResolution) (c d : Nat) :
    ∃ n : Nat, ∀ {ordinary parts lines : CNF} {footprint : Clause},
      BoundedReplay (formula n) ordinary parts footprint lines →
      [] ∈ lines ++ formula n →
      c * (size (formula n) + 1) ^ d < Budget ordinary parts footprint := by
  obtain ⟨n, lower, strict, boundary⟩ := source (c + 1) (d + 1)
  refine ⟨n, ?_⟩
  intro ordinary parts lines footprint run empty
  have bound := transfer boundary run empty
  let u := size (formula n) + 1
  have upos : 1 ≤ u := by dsimp [u]; omega
  have upow : 1 ≤ u ^ d := Nat.one_le_pow d u upos
  have first : c * u ^ d ≤ c * (u ^ d * u) :=
    Nat.mul_le_mul_left c (by simpa using Nat.mul_le_mul_left (u ^ d) upos)
  have second : (formula n).length ≤ u ^ d * u :=
    Nat.le_trans (show (formula n).length ≤ u by dsimp [u, size]; omega) (by simpa using Nat.mul_le_mul_right u upow)
  have absorb : c * u ^ d + (formula n).length ≤ (c + 1) * u ^ (d + 1) := by
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add first second
  change (c + 1) * u ^ (d + 1) < lower at strict
  change c * u ^ d < Budget ordinary parts footprint
  omega

#print axioms inputSize
#print axioms unsatisfiable
#print axioms transfer
#print axioms superpolynomialReplay

end SatResolutionPigeonhole
