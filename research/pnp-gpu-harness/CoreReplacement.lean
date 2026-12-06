import AsymmetricScan

/-! A width-preserving core replacement and the core-first bypass.
The proof applies to a hard core as well as an easy core. It bounds
requests using only the core's variables; it does not bound the
difficulty of searching the core itself. -/

namespace CoreReplacement

open SatNeuralCache AsymmetricScan

abbrev FormulaOn (V : Type) := List (List (V × Bool))

def ornaments {n : Nat} (s : State n) : FormulaOn (Node n) :=
  (((List.finRange n).flatMap fun i => block i (s i)) ++
    (List.finRange n).map ScanCache.bridge).map (ScanRename.rename Node.base) ++ tags n

theorem ornamentsWidth {n : Nat} (s : State n) {c : AsymmetricScan.Clause n}
    (h : c ∈ ornaments s) : 2 ≤ c.length ∧ c.length ≤ 3 := by
  apply AsymmetricScan.width s
  rcases List.mem_append.mp h with old | tagsMem
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp old
    apply List.mem_append.mpr
    left
    apply List.mem_map.mpr
    refine ⟨d, ?_, rfl⟩
    rcases List.mem_append.mp hd with blocks | bridges
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl blocks)))
    · exact List.mem_append.mpr (.inr bridges)
  · exact List.mem_append.mpr (.inr tagsMem)

def joined {n : Nat} {V : Type} (s : State n) (hard : FormulaOn V) (anchor : V) :
    FormulaOn (Sum (Node n) V) :=
  hard.map (ScanRename.rename Sum.inr) ++
  [[(Sum.inl (.base .conflictA), true), (Sum.inr anchor, true)]] ++
  (ornaments s).map (ScanRename.rename Sum.inl)

theorem joinedWidth {n : Nat} {V : Type} (s : State n) (hard : FormulaOn V) (anchor : V)
    (width : ∀ c ∈ hard, 2 ≤ c.length ∧ c.length ≤ 3)
    {c : List (Sum (Node n) V × Bool)} (hc : c ∈ joined s hard anchor) :
    2 ≤ c.length ∧ c.length ≤ 3 := by
  rcases List.mem_append.mp hc with rest | ornament
  · rcases List.mem_append.mp rest with inCore | bridge
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp inCore
      simpa [ScanRename.rename] using width d hd
    · simp only [List.mem_singleton] at bridge
      subst c
      simp
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ornament
    simpa [ScanRename.rename] using ornamentsWidth s hd

def finishCore {n : Nat} {V : Type} (a : V → Bool) :
    List (Sum (Node n) V × Bool) → Option (List (Sum (Node n) V × Bool)) :=
  fun c => if c.any (fun l => match l.1 with
      | .inr v => a v == l.2
      | .inl _ => false) then none
    else some (c.filter fun l => match l.1 with
      | .inr _ => false
      | .inl _ => true)

def CoreUnsat {V : Type} (f : FormulaOn V) : Prop :=
  ∀ a : V → Bool, ∃ c ∈ f, ∀ l ∈ c, a l.1 ≠ l.2

/-- Assigning only core variables already produces an empty clause.
Hence suffix search on the selector decoration is never necessary. -/
theorem coreConflict {n : Nat} {V : Type} (s : State n) (hard : FormulaOn V)
    (anchor : V) (unsat : CoreUnsat hard) (a : V → Bool) :
    [] ∈ (joined s hard anchor).filterMap (finishCore a) := by
  obtain ⟨c, hc, falseLits⟩ := unsat a
  apply List.mem_filterMap.mpr
  refine ⟨ScanRename.rename Sum.inr c, ?_, ?_⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))))
  · have noneTrue : (c.any fun l => a l.1 == l.2) = false := by
      simpa using falseLits
    simp [finishCore, ScanRename.rename, List.any_map, Function.comp_def,
      noneTrue, List.filter_map]

inductive Requests where
  | terminal
  | split (left right : Requests)

def Requests.count : Requests → Nat
  | .terminal => 1
  | .split l r => 1 + l.count + r.count

def Requests.depth : Requests → Nat
  | .terminal => 0
  | .split l r => 1 + max l.depth r.depth

/-- For a core-first run that exhausts k core variables, each binary request
tree needs at most 2^(k+1)-1 requests. Pruning, including unit conflicts
and hits, can stop either child early. -/
theorem Requests.bound (t : Requests) {k : Nat} (h : t.depth ≤ k) :
    t.count + 1 ≤ 2 ^ (k + 1) := by
  induction t generalizing k with
  | terminal =>
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    simp [Requests.count, Nat.pow_succ]
    omega
  | split l r ihl ihr =>
    cases k with
    | zero => simp [Requests.depth] at h
    | succ k =>
      have hh : max l.depth r.depth ≤ k := by
        have le : 1 + max l.depth r.depth ≤ k + 1 := h
        omega
      have lb := ihl (Nat.le_trans (Nat.le_max_left _ _) hh)
      have rb := ihr (Nat.le_trans (Nat.le_max_right _ _) hh)
      simp [Requests.count]
      omega

inductive PigeonVar where
  | original (index : Nat)
  | auxiliary (row step : Nat)

abbrev PigeonLit := PigeonVar × Bool

/-- A long positive row is split into a chain of ternary clauses.
Each row and each split position have their own auxiliary variable. -/
def chain (row : Nat) : Nat → Nat → List PigeonLit → FormulaOn PigeonVar
  | 0, _, xs => [xs]
  | fuel + 1, step, a :: b :: c :: d :: rest =>
      [a, b, (.auxiliary row step, true)] ::
      chain row fuel (step + 1) ((.auxiliary row step, false) :: c :: d :: rest)
  | _ + 1, _, xs => [xs]

private theorem chainWidth (row : Nat) {fuel step : Nat} {xs : List PigeonLit}
    (enough : xs.length ≤ fuel) (atLeast : 2 ≤ xs.length) {c : List PigeonLit}
    (mem : c ∈ chain row fuel step xs) : 2 ≤ c.length ∧ c.length ≤ 3 := by
  induction fuel generalizing step xs with
  | zero => omega
  | succ fuel ih =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩
    · simp at atLeast
    · simp at atLeast
    · have eq : c = [a, b] := by simpa [chain] using mem
      simp [eq]
    · have eq : c = [a, b, d] := by simpa [chain] using mem
      simp [eq]
    · rcases List.mem_cons.mp mem with head | tail
      · subst c
        simp
      · apply ih (step := step + 1) (xs := (.auxiliary row step, false) :: d :: e :: rest)
        · simp at enough ⊢
          omega
        · simp
        · exact tail

private theorem chainSound (row : Nat) (fuel step : Nat) (xs : List PigeonLit)
    (a : PigeonVar → Bool)
    (sat : ∀ c ∈ chain row fuel step xs, ∃ l ∈ c, a l.1 = l.2) :
    ∃ l ∈ xs, a l.1 = l.2 := by
  induction fuel generalizing step xs with
  | zero => exact sat _ (by simp [chain])
  | succ fuel ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩
    · exact sat _ (by simp [chain])
    · exact sat _ (by simp [chain])
    · exact sat _ (by simp [chain])
    · exact sat _ (by simp [chain])
    · obtain ⟨l, member, yes⟩ := sat _ List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with eq | eq | eq
      · exact ⟨l, by simp [eq], yes⟩
      · exact ⟨l, by simp [eq], yes⟩
      · subst l
        obtain ⟨l, inner, trueLit⟩ := ih (step + 1)
          ((.auxiliary row step, false) :: z :: w :: rest)
          (fun c cMem => sat c (List.mem_cons_of_mem _ cMem))
        rcases List.mem_cons.mp inner with rfl | present
        · exact False.elim (Bool.noConfusion (trueLit.symm.trans yes))
        · exact ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ present), trueLit⟩

def pigeonhole3 (holes : Nat) : FormulaOn PigeonVar :=
  (SatResolutionPigeonhole.pigeons holes).flatMap
    (fun row =>
      let xs := (SatResolutionPigeonhole.holes holes).map fun h =>
        (PigeonVar.original (SatResolutionPigeonhole.var holes row h), true)
      chain row xs.length 0 xs) ++
  (SatResolutionPigeonhole.collisionClauses holes).map (ScanRename.rename PigeonVar.original)

theorem pigeonhole3Width {holes : Nat} (enough : 2 ≤ holes) {c : List PigeonLit}
    (hc : c ∈ pigeonhole3 holes) : 2 ≤ c.length ∧ c.length ≤ 3 := by
  rcases List.mem_append.mp hc with rows | collision
  · obtain ⟨row, _, mem⟩ := List.mem_flatMap.mp rows
    exact chainWidth row (Nat.le_refl _) (by simpa [SatResolutionPigeonhole.holes] using enough) mem
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp collision
    obtain ⟨⟨p, q⟩, _, inside⟩ := List.mem_flatMap.mp hd
    obtain ⟨h, _, eq⟩ := List.mem_map.mp inside
    subst d
    simp [ScanRename.rename]

theorem pigeonhole3Unsat (holes : Nat) : CoreUnsat (pigeonhole3 holes) := by
  classical
  intro a
  apply Classical.byContradiction
  intro noConflict
  have sat : ∀ c ∈ pigeonhole3 holes, ∃ l ∈ c, a l.1 = l.2 := by
    intro c hc
    apply Classical.byContradiction
    intro noTrue
    exact noConflict ⟨c, hc, fun l hl yes => noTrue ⟨l, hl, yes⟩⟩
  apply SatResolutionPigeonhole.unsatisfiable holes (a ∘ PigeonVar.original)
  intro c hc
  rcases List.mem_append.mp hc with rows | collision
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp rows
    let rowLits := (SatResolutionPigeonhole.holes holes).map fun h =>
      (PigeonVar.original (SatResolutionPigeonhole.var holes row h), true)
    obtain ⟨l, hl, yes⟩ := chainSound row rowLits.length 0 rowLits a
      (fun d hd => sat d (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨row, hrow, hd⟩))))
    obtain ⟨h, hHole, rfl⟩ := List.mem_map.mp hl
    exact ⟨(SatResolutionPigeonhole.var holes row h, true),
      List.mem_map.mpr ⟨h, hHole, rfl⟩, yes⟩
  · obtain ⟨l, hl, yes⟩ := sat (ScanRename.rename PigeonVar.original c)
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, collision, rfl⟩)))
    obtain ⟨pre, preMem, rfl⟩ := List.mem_map.mp hl
    exact ⟨pre, preMem, yes⟩


end CoreReplacement

#print axioms CoreReplacement.joinedWidth
#print axioms CoreReplacement.coreConflict
#print axioms CoreReplacement.Requests.bound

#print axioms CoreReplacement.pigeonhole3Width
#print axioms CoreReplacement.pigeonhole3Unsat
