import SatResolutionDrat

/-! Cook's recursive DRAT refutation of the unary pigeonhole principle.
Each round introduces four clauses per new cell, two RUP clauses per
new collision, and one RUP clause per retained pigeon. -/

namespace SatResolutionCook

open SatResolutionCache (Literal Clause CNF)
open SatResolutionRup (Tautological rejected Propagates)
open SatResolutionRupAdditions (Conflict)
open SatResolutionDrat (Rup DratTrace cookGate Fresh)
open SatResolutionPigeonhole (pairs pigeons holes var formula)
open SatResolutionCritical (Edge)
open SatResolutionRestriction (grid mem_grid gridLength gridNodup)

def pos (v : Nat) : Literal := (v, true)
def neg (v : Nat) : Literal := (v, false)

@[simp] theorem flip_pos (v : Nat) : SatResolutionRup.flip (pos v) = neg v := rfl
@[simp] theorem flip_neg (v : Nat) : SatResolutionRup.flip (neg v) = pos v := rfl

/-- A reason may be represented by a subclause. This also makes the
    orientation of a binary collision clause irrelevant. -/
def Has (f : CNF) (c : Clause) : Prop := ∃ d ∈ f, d ⊆ c

theorem Has.ofMem {f : CNF} {c : Clause} (mem : c ∈ f) : Has f c :=
  ⟨c, mem, fun _ h => h⟩

theorem Has.mono {source target : CNF} {c : Clause} (has : Has source c) (sub : source ⊆ target) :
    Has target c := by
  obtain ⟨d, hd, covered⟩ := has
  exact ⟨d, sub hd, covered⟩

/-- A planned propagation may repeat a unit or find a conflict early.
    The normalization theorem below removes repeats and stops at conflict. -/
inductive UnitPlan (f : CNF) (guard : Clause) : List Literal → Prop
  | nil : UnitPlan f guard []
  | add {prior : List Literal} {l : Literal} :
      UnitPlan f guard prior → Has f (l :: rejected guard prior) → UnitPlan f guard (l :: prior)

private theorem rejectsGuard {guard units : Clause} {l : Literal} (h : l ∈ guard) :
    l ∈ rejected guard units := List.mem_append.mpr (.inr h)

private theorem rejectsUnit {guard units : Clause} {l : Literal} (h : l ∈ units) :
    SatResolutionRup.flip l ∈ rejected guard units :=
  List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l, h, rfl⟩))

private theorem addRejected {guard units : Clause} {l : Literal} :
    rejected guard units ⊆ rejected guard (l :: units) :=
  fun _ h => List.mem_cons_of_mem _ h

private theorem rejectedAppend (guard added prior : Clause) :
    rejected guard prior ⊆ rejected guard (added ++ prior) := by
  intro l hl
  rcases List.mem_append.mp hl with units | fromGuard
  · apply List.mem_append.mpr
    left
    rw [List.map_append]
    exact List.mem_append.mpr (.inr units)
  · exact rejectsGuard fromGuard

theorem UnitPlan.normalize {f : CNF} {guard units : Clause} (plan : UnitPlan f guard units) :
    Conflict f guard ∨
      ∃ actual, Propagates f guard actual ∧ rejected guard units ⊆ rejected guard actual := by
  classical
  induction plan with
  | nil => exact .inr ⟨[], .nil, fun _ h => h⟩
  | @add prior l _ has ih =>
      rcases ih with conflict | ⟨actual, propagated, covered⟩
      · exact .inl conflict
      · obtain ⟨reason, mem, reasonSub⟩ := has
        have removed : reason ⊆ l :: rejected guard actual := by
          intro u hu
          rcases List.mem_cons.mp (reasonSub hu) with rfl | earlier
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (covered earlier)
        have canClose (sub : reason ⊆ rejected guard actual) : Conflict f guard :=
          ⟨actual, propagated, reason, mem, sub⟩
        by_cases alreadyFalse : l ∈ rejected guard actual
        · exact .inl (canClose (fun _ h => (List.mem_cons.mp (removed h)).elim
            (fun eq => eq ▸ alreadyFalse) (fun old => old)))
        · by_cases alreadyTrue : SatResolutionRup.flip l ∈ rejected guard actual
          · exact .inr ⟨actual, propagated, fun _ h => (List.mem_cons.mp h).elim
              (fun eq => eq ▸ alreadyTrue) (fun old => covered old)⟩
          · by_cases present : l ∈ reason
            · refine .inr ⟨l :: actual, .unit propagated mem present removed alreadyFalse alreadyTrue, ?_⟩
              intro u hu
              rcases List.mem_cons.mp hu with rfl | earlier
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (covered earlier)
            · exact .inl (canClose (fun _ h => (List.mem_cons.mp (removed h)).elim
                (fun eq => False.elim (present (eq ▸ h))) (fun old => old)))

theorem UnitPlan.finish {f : CNF} {guard units : Clause} (plan : UnitPlan f guard units)
    (conflict : Has f (rejected guard units)) : Rup f guard := by
  right
  rcases plan.normalize with early | ⟨actual, propagated, covers⟩
  · exact early
  · obtain ⟨d, mem, sub⟩ := conflict
    exact ⟨actual, propagated, d, mem, fun _ h => covers (sub h)⟩

theorem UnitPlan.addReason {f : CNF} {guard units rest : Clause} {l : Literal}
    (plan : UnitPlan f guard units) (reason : Has f (l :: rest))
    (restFalse : rest ⊆ rejected guard units) : UnitPlan f guard (l :: units) := by
  obtain ⟨d, mem, sub⟩ := reason
  refine .add plan ⟨d, mem, ?_⟩
  intro u hu
  rcases List.mem_cons.mp (sub hu) with rfl | inRest
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (restFalse inRest)

theorem UnitPlan.addList {α : Type} {f : CNF} {guard prior : Clause}
    (plan : UnitPlan f guard prior) (xs : List α) (unit : α → Literal)
    (reasons : ∀ x ∈ xs, Has f (unit x :: rejected guard prior)) :
    UnitPlan f guard (xs.map unit ++ prior) := by
  induction xs with
  | nil => exact plan
  | cons x tail ih =>
      exact (ih (fun y hy => reasons y (List.mem_cons_of_mem _ hy))).addReason
        (reasons x List.mem_cons_self) (rejectedAppend _ _ _)

def row (x : Nat → Nat → Nat) (n p : Nat) : Clause :=
  (holes n).map fun h => pos (x p h)

def collision (x : Nat → Nat → Nat) (p q h : Nat) : Clause :=
  [neg (x p h), neg (x q h)]

structure Inputs (n : Nat) (x y : Nat → Nat → Nat) (f : CNF) : Prop where
  oldRow : ∀ p, p ≤ n + 1 → row x (n + 1) p ∈ f
  oldCollision : ∀ p q h, p ≤ n + 1 → q ≤ n + 1 → p ≠ q → h < n + 1 →
    Has f (collision x p q h)
  gate : ∀ p h, p ≤ n → h < n →
    cookGate (y p h) (pos (x p h)) (pos (x p n)) (pos (x (n + 1) h)) ⊆ f

private theorem rowMember {x : Nat → Nat → Nat} {n p h : Nat} (within : h < n) :
    pos (x p h) ∈ row x n p :=
  List.mem_map.mpr ⟨h, List.mem_range.mpr within, rfl⟩

private theorem rowStep {n : Nat} {x y : Nat → Nat → Nat} {f : CNF}
    (input : Inputs n x y f) {p : Nat} (pBound : p ≤ n) : Rup f (row y n p) := by
  let guard := row y n p
  let low := (holes n).map fun h => neg (x p h)
  have omitOld : UnitPlan f guard low := by
    have reasons (h : Nat) (hh : h ∈ holes n) :
        Has f (neg (x p h) :: rejected guard []) := by
      have bound := List.mem_range.mp hh
      refine ⟨[pos (y p h), neg (x p h)], input.gate p h pBound bound (by simp [cookGate, pos, neg, SatResolutionRup.flip]), ?_⟩
      intro l hl
      rcases (show l = pos (y p h) ∨ l = neg (x p h) by simpa using hl) with rfl | rfl
      · exact List.mem_cons_of_mem _ (rejectsGuard (rowMember bound))
      · exact List.mem_cons_self
    simpa [low] using UnitPlan.addList (f := f) (guard := guard) (prior := [])
      .nil (holes n) (fun h => neg (x p h)) reasons
  have last : UnitPlan f guard (pos (x p n) :: low) := by
    apply UnitPlan.add (l := pos (x p n)) omitOld
    refine ⟨row x (n + 1) p, input.oldRow p (by omega), ?_⟩
    intro l hl
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
    have bound : h < n + 1 := List.mem_range.mp hh
    by_cases before : h < n
    · exact List.mem_cons_of_mem _ (rejectsUnit (l := neg (x p h))
        (List.mem_map.mpr ⟨h, List.mem_range.mpr before, rfl⟩))
    · have eq : h = n := by omega
      subst h
      exact List.mem_cons_self
  let anchor := neg (x (n + 1) n) :: pos (x p n) :: low
  have blocked : UnitPlan f guard anchor := by
    apply last.addReason (rest := [neg (x p n)])
    · obtain ⟨d, hd, sub⟩ := input.oldCollision p (n + 1) n (by omega) (by omega) (by omega) (by omega)
      refine ⟨d, hd, ?_⟩
      intro l hl
      simpa [collision, or_comm] using sub hl
    · intro l hl
      have eq : l = neg (x p n) := by simpa using hl
      subst l
      exact rejectsUnit (l := pos (x p n)) List.mem_cons_self
  let complete := (holes n).map (fun h => neg (x (n + 1) h)) ++ anchor
  have plan : UnitPlan f guard complete := by
    apply blocked.addList
    intro h hh
    have bound := List.mem_range.mp hh
    refine ⟨[pos (y p h), neg (x p n), neg (x (n + 1) h)],
      input.gate p h pBound bound (by simp [cookGate, pos, neg, SatResolutionRup.flip]), ?_⟩
    intro l hl
    rcases (show l = pos (y p h) ∨ l = neg (x p n) ∨ l = neg (x (n + 1) h)
        by simpa using hl) with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ (rejectsGuard (rowMember bound))
    · exact List.mem_cons_of_mem _ (rejectsUnit (l := pos (x p n)) (by simp [anchor]))
    · exact List.mem_cons_self
  apply plan.finish
  refine ⟨row x (n + 1) (n + 1), input.oldRow (n + 1) (by omega), ?_⟩
  intro l hl
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
  have bound : h < n + 1 := List.mem_range.mp hh
  by_cases before : h < n
  · exact rejectsUnit (l := neg (x (n + 1) h)) (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨h, List.mem_range.mpr before, rfl⟩)))
  · have eq : h = n := by omega
    subst h
    exact rejectsUnit (l := neg (x (n + 1) n)) (List.mem_append.mpr (.inr List.mem_cons_self))

theorem Inputs.mono {n : Nat} {x y : Nat → Nat → Nat} {source target : CNF}
    (input : Inputs n x y source) (sub : source ⊆ target) : Inputs n x y target where
  oldRow p hp := sub (input.oldRow p hp)
  oldCollision p q h hp hq ne hh := (input.oldCollision p q h hp hq ne hh).mono sub
  gate p h hp hh := fun _ hd => sub (input.gate p h hp hh hd)

def collisionAid (x y : Nat → Nat → Nat) (p q h : Nat) : Clause :=
  [neg (y p h), neg (y q h), neg (x p h)]

private theorem collisionAidRup {n : Nat} {x y : Nat → Nat → Nat} {f : CNF}
    (input : Inputs n x y f) {p q h : Nat} (hp : p ≤ n) (hq : q ≤ n)
    (ne : p ≠ q) (hh : h < n) : Rup f (collisionAid x y p q h) := by
  let guard := collisionAid x y p q h
  have first : UnitPlan f guard [neg (x q h)] := by
    refine UnitPlan.addReason .nil ?_ (rest := [neg (x p h)]) ?_
    · obtain ⟨d, hd, sub⟩ := input.oldCollision p q h (by omega) (by omega) ne (by omega)
      exact ⟨d, hd, fun _ ha => by simpa [collision, or_comm] using sub ha⟩
    · simp [guard, collisionAid, rejected]
  have second : UnitPlan f guard [neg (x (n + 1) h), neg (x q h)] := by
    refine first.addReason ?_ (rest := [neg (x p h)]) ?_
    · obtain ⟨d, hd, sub⟩ := input.oldCollision p (n + 1) h
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨d, hd, fun _ ha => by simpa [collision, or_comm] using sub ha⟩
    · simp [guard, collisionAid, rejected]
  apply second.finish
  refine ⟨[neg (y q h), pos (x q h), pos (x (n + 1) h)],
    input.gate q h hq hh (by simp [cookGate, pos, neg, SatResolutionRup.flip]), ?_⟩
  simp [guard, collisionAid, rejected]

private theorem collisionRup {n : Nat} {x y : Nat → Nat → Nat} {f : CNF}
    (input : Inputs n x y f) {p q h : Nat} (hp : p ≤ n) (hq : q ≤ n)
    (ne : p ≠ q) (hh : h < n) (aid : collisionAid x y p q h ∈ f) :
    Rup f (collision y p q h) := by
  let guard := collision y p q h
  let a := neg (x p h)
  let b := pos (x p n)
  let c := pos (x (n + 1) h)
  let d := neg (x q n)
  let e := neg (x q h)
  have one : UnitPlan f guard [a] := by
    refine UnitPlan.addReason .nil ?_ (rest := guard) (fun _ h => h)
    refine ⟨_, aid, ?_⟩
    intro l hl
    simpa [collisionAid, guard, collision, a, or_comm, or_left_comm, or_assoc] using hl
  have two : UnitPlan f guard [b, a] := by
    refine one.addReason ?_ (rest := [neg (y p h), pos (x p h)]) ?_
    · refine ⟨[neg (y p h), pos (x p h), b],
        input.gate p h hp hh (by simp [cookGate, b, pos, neg, SatResolutionRup.flip]), ?_⟩
      intro l hl
      simpa [or_comm, or_left_comm, or_assoc] using hl
    · simp [guard, collision, rejected, a]
  have three : UnitPlan f guard [c, b, a] := by
    refine two.addReason ?_ (rest := [neg (y p h), pos (x p h)]) ?_
    · refine ⟨[neg (y p h), pos (x p h), c],
        input.gate p h hp hh (by simp [cookGate, c, pos, neg, SatResolutionRup.flip]), ?_⟩
      intro l hl
      simpa [or_comm, or_left_comm, or_assoc] using hl
    · simp [guard, collision, rejected, a, b]
  have four : UnitPlan f guard [d, c, b, a] := by
    refine three.addReason ?_ (rest := [neg (x p n)]) ?_
    · obtain ⟨why, mem, sub⟩ :=
        input.oldCollision p q n (by omega) (by omega) ne (by omega)
      exact ⟨why, mem, fun _ h => by simpa [d, collision, or_comm] using sub h⟩
    · simp [guard, collision, rejected, a, b, c]
  have five : UnitPlan f guard [e, d, c, b, a] := by
    refine four.addReason ?_ (rest := [neg (x (n + 1) h)]) ?_
    · obtain ⟨why, mem, sub⟩ := input.oldCollision (n + 1) q h
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨why, mem, fun _ h => by simpa [e, collision, or_comm] using sub h⟩
    · simp [guard, collision, rejected, a, b, c, d]
  apply five.finish
  refine ⟨[neg (y q h), pos (x q h), pos (x q n)],
    input.gate q h hq hh (by simp [cookGate, pos, neg, SatResolutionRup.flip]), ?_⟩
  simp [guard, collision, rejected, a, b, c, d, e]

abbrev Job := Nat × Nat × Nat

def collisionJobs (n : Nat) : List Job :=
  (pairs (pigeons n)).flatMap fun (p, q) => (holes n).map fun h => (p, q, h)

def gridFormula (x : Nat → Nat → Nat) (n : Nat) : CNF :=
  (pigeons n).map (row x n) ++ (collisionJobs n).map fun (p, q, h) => collision x p q h

theorem nativeFormula (n : Nat) : gridFormula (var n) n = formula n := by
  simp [gridFormula, formula, SatResolutionPigeonhole.positiveClauses,
    SatResolutionPigeonhole.collisionClauses, collisionJobs, List.map_flatMap,
    List.map_map, Function.comp_def, row, pos, collision, neg]

private theorem oldRows {x : Nat → Nat → Nat} {n p : Nat} (bound : p ≤ n) :
    row x n p ∈ gridFormula x n :=
  List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le bound), rfl⟩))

private theorem collisionJobMem {n p q h : Nat} (pair : (p, q) ∈ pairs (pigeons n))
    (hole : h < n) : (p, q, h) ∈ collisionJobs n :=
  List.mem_flatMap.mpr ⟨(p, q), pair, List.mem_map.mpr
    ⟨h, List.mem_range.mpr hole, rfl⟩⟩

private theorem oldCollisions {x : Nat → Nat → Nat} {n p q h : Nat}
    (hp : p ≤ n) (hq : q ≤ n) (ne : p ≠ q) (within : h < n) :
    Has (gridFormula x n) (collision x p q h) := by
  have hit (a b : Nat) (pair : (a, b) ∈ pairs (pigeons n)) :
      collision x a b h ∈ gridFormula x n :=
    List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨(a, b, h), collisionJobMem pair within, rfl⟩))
  rcases SatResolutionPigeonhole.pair_mem
      (List.mem_range.mpr (Nat.lt_succ_of_le hp))
      (List.mem_range.mpr (Nat.lt_succ_of_le hq)) ne with left | right
  · exact Has.ofMem (hit p q left)
  · exact ⟨_, hit q p right, fun _ h => by simpa [collision, or_comm] using h⟩

private theorem pairBounds {ps : List Nat} {p q : Nat} (unique : ps.Nodup)
    (entry : (p, q) ∈ pairs ps) : p ∈ ps ∧ q ∈ ps ∧ p ≠ q := by
  induction ps with
  | nil => simp [pairs] at entry
  | cons x tail ih =>
      obtain ⟨fresh, tailNoDup⟩ := List.nodup_cons.mp unique
      rcases List.mem_append.mp entry with head | rest
      · obtain ⟨y, hy, eq⟩ := List.mem_map.mp head
        cases eq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy, fun eq => fresh (eq ▸ hy)⟩
      · obtain ⟨hp, hq, ne⟩ := ih tailNoDup rest
        exact ⟨List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hq, ne⟩

def Job.Valid (n : Nat) (job : Job) : Prop :=
  job.1 ≤ n ∧ job.2.1 ≤ n ∧ job.1 ≠ job.2.1 ∧ job.2.2 < n

theorem collisionJobsValid (n : Nat) (job : Job) (mem : job ∈ collisionJobs n) :
    job.Valid n := by
  obtain ⟨⟨p, q⟩, pair, inner⟩ := List.mem_flatMap.mp mem
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp inner
  obtain ⟨hp, hq, ne⟩ := pairBounds List.nodup_range pair
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hp), Nat.le_of_lt_succ (List.mem_range.mp hq),
    ne, List.mem_range.mp hh⟩

def cellGate (n : Nat) (x y : Nat → Nat → Nat) (e : Edge) : CNF :=
  cookGate (y e.1 e.2) (pos (x e.1 e.2)) (pos (x e.1 n)) (pos (x (n + 1) e.2))

def gateBlock (n : Nat) (x y : Nat → Nat → Nat) (cells : List Edge) : CNF :=
  cells.reverse.flatMap (cellGate n x y)

private theorem gateMember {n : Nat} {x y : Nat → Nat → Nat} {cells : List Edge} {e : Edge}
    (mem : e ∈ cells) : cellGate n x y e ⊆ gateBlock n x y cells :=
  fun _ h => List.mem_flatMap.mpr ⟨e, List.mem_reverse.mpr mem, h⟩

private theorem gateFresh {z a b c w : Nat} (hz : z ≠ w)
    (ha : a ≠ w) (hb : b ≠ w) (hc : c ≠ w) :
    Fresh (cookGate z (pos a) (pos b) (pos c)) w := by
  intro d hd l hl
  simp [cookGate] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    simp [pos] at hl
    rcases hl with rfl | rfl | rfl <;> first | exact hz | exact ha | exact hb | exact hc

/-- Introduce all cells in a checked schedule. Freshness is maintained for
    every cell still to be introduced. -/
theorem addGates {base : CNF} {n : Nat} (x y : Nat → Nat → Nat)
    (cells : List Edge) (unique : cells.Nodup)
    (distinct : ∀ p ∈ cells, ∀ q ∈ cells, p ≠ q → y p.1 p.2 ≠ y q.1 q.2)
    (disjoint : ∀ p ∈ cells, ∀ q ∈ cells,
      x p.1 p.2 ≠ y q.1 q.2 ∧ x p.1 n ≠ y q.1 q.2 ∧ x (n + 1) p.2 ≠ y q.1 q.2)
    {active : CNF} {cost : Nat} (proof : DratTrace base cost active)
    (fresh : ∀ e ∈ cells, Fresh active (y e.1 e.2)) :
    DratTrace base (cost + 4 * cells.length) (gateBlock n x y cells ++ active) := by
  induction cells generalizing active cost with
  | nil => simpa [gateBlock] using proof
  | cons e rest ih =>
      obtain ⟨absent, uniqueTail⟩ := List.nodup_cons.mp unique
      have he : e ∈ e :: rest := List.mem_cons_self
      have ⟨ha, hb, hc⟩ := disjoint e he e he
      have one : DratTrace base (cost + 4) (cellGate n x y e ++ active) :=
        SatResolutionDrat.introduceCookGate proof (fresh e he) ha hb hc
      have tailFresh : ∀ z ∈ rest, Fresh (cellGate n x y e ++ active) (y z.1 z.2) := by
        intro z hz d hd
        have hz' := List.mem_cons_of_mem e hz
        rcases List.mem_append.mp hd with newClause | oldClause
        · have different : e ≠ z := fun eq => absent (eq.symm ▸ hz)
          have ⟨da, db, dc⟩ := disjoint e he z hz'
          exact gateFresh (distinct e he z hz' different) da db dc d newClause
        · exact fresh z hz' d oldClause
      have tail := ih uniqueTail
        (fun p hp q hq => distinct p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        (fun p hp q hq => disjoint p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        one tailFresh
      simpa [gateBlock, List.reverse_cons, List.flatMap_append, List.append_assoc,
        Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail

def jobBlock (x y : Nat → Nat → Nat) (job : Job) : CNF :=
  [collision y job.1 job.2.1 job.2.2, collisionAid x y job.1 job.2.1 job.2.2]

def collisionsBlock (x y : Nat → Nat → Nat) (jobs : List Job) : CNF :=
  jobs.reverse.flatMap (jobBlock x y)

theorem addCollisions {base : CNF} {n : Nat} {x y : Nat → Nat → Nat}
    (jobs : List Job) (valid : ∀ job ∈ jobs, job.Valid n)
    {active : CNF} {cost : Nat} (proof : DratTrace base cost active)
    (input : Inputs n x y active) :
    DratTrace base (cost + 2 * jobs.length) (collisionsBlock x y jobs ++ active) := by
  induction jobs generalizing active cost with
  | nil => simpa [collisionsBlock] using proof
  | cons job rest ih =>
      rcases job with ⟨p, q, h⟩
      obtain ⟨hp, hq, ne, hh⟩ := valid (p, q, h) List.mem_cons_self
      have aid := collisionAidRup input hp hq ne hh
      have withAid : Inputs n x y (collisionAid x y p q h :: active) :=
        input.mono (fun _ mem => List.mem_cons_of_mem _ mem)
      have main := collisionRup withAid hp hq ne hh List.mem_cons_self
      have two : DratTrace base (cost + 2) (jobBlock x y (p, q, h) ++ active) :=
        .rup (.rup proof aid) main
      have all := ih (fun job h => valid job (List.mem_cons_of_mem _ h)) two
        (input.mono (fun _ h => List.mem_append.mpr (.inr h)))
      simpa [collisionsBlock, List.reverse_cons, List.flatMap_append, List.append_assoc,
        Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using all

theorem addRows {base : CNF} {n : Nat} {x y : Nat → Nat → Nat} (rows : List Nat)
    (valid : ∀ p ∈ rows, p ≤ n) {active : CNF} {cost : Nat}
    (proof : DratTrace base cost active) (input : Inputs n x y active) :
    DratTrace base (cost + rows.length) (rows.reverse.map (row y n) ++ active) := by
  induction rows generalizing active cost with
  | nil => simpa using proof
  | cons p rest ih =>
      have one := DratTrace.rup proof (rowStep input (valid p List.mem_cons_self))
      have all := ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)) one
        (input.mono (fun _ h => List.mem_cons_of_mem _ h))
      simpa [List.reverse_cons, List.map_append, List.append_assoc,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using all

def shift (offset n p h : Nat) : Nat := offset + var n p h

def nextOffset (offset n : Nat) : Nat := offset + (n + 1) * n

private theorem oldVarBound {offset n p h : Nat} (hp : p ≤ n) (hh : h < n) :
    shift offset n p h < nextOffset offset n := by
  unfold shift nextOffset var
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n hp) hh) offset

private theorem gridFresh {offset n z : Nat} (later : nextOffset offset n ≤ z) :
    Fresh (gridFormula (shift offset n) n) z := by
  intro c hc l hl
  have below : l.1 < nextOffset offset n := by
    rcases List.mem_append.mp hc with rowClause | pairClause
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp rowClause
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
      exact oldVarBound (Nat.le_of_lt_succ (List.mem_range.mp hp)) (List.mem_range.mp hh)
    · obtain ⟨⟨p, q, h⟩, job, rfl⟩ := List.mem_map.mp pairClause
      have ⟨hp, hq, _, hh⟩ := collisionJobsValid n (p, q, h) job
      rcases (show l = neg (shift offset n p h) ∨ l = neg (shift offset n q h)
          by simpa [collision] using hl) with rfl | rfl
      · exact oldVarBound hp hh
      · exact oldVarBound hq hh
  omega

def roundCost (n : Nat) : Nat :=
  4 * (grid n).length + 2 * (collisionJobs n).length + (pigeons n).length

/-- The complete round derives the smaller unary CNF and deletes the old
    clauses and local helpers. Only the additions are charged. -/
theorem reduceGrid {base : CNF} {cost offset n : Nat}
    (proof : DratTrace base cost (gridFormula (shift offset (n + 1)) (n + 1))) :
    DratTrace base (cost + roundCost n)
      (gridFormula (shift (nextOffset offset (n + 1)) n) n) := by
  let newOffset := nextOffset offset (n + 1)
  let x := shift offset (n + 1)
  let y := shift newOffset n
  let original := gridFormula x (n + 1)
  let introduced := gateBlock n x y (grid n)
  have newVariable (e : Edge) : newOffset ≤ y e.1 e.2 := by simp [y, shift]
  have fresh (e : Edge) (_ : e ∈ grid n) : Fresh original (y e.1 e.2) :=
    gridFresh (newVariable e)
  have disjoint (e : Edge) (he : e ∈ grid n) (z : Edge) (_ : z ∈ grid n) :
      x e.1 e.2 ≠ y z.1 z.2 ∧ x e.1 n ≠ y z.1 z.2 ∧ x (n + 1) e.2 ≠ y z.1 z.2 := by
    have ⟨rowBound, holeBound⟩ := mem_grid.mp he
    have low1 : x e.1 e.2 < newOffset := oldVarBound (by omega) (by omega)
    have low2 : x e.1 n < newOffset := oldVarBound (by omega) (by omega)
    have low3 : x (n + 1) e.2 < newOffset := oldVarBound (by omega) (by omega)
    have high := newVariable z
    exact ⟨by omega, by omega, by omega⟩
  have distinct (e : Edge) (he : e ∈ grid n) (z : Edge) (hz : z ∈ grid n)
      (ne : e ≠ z) : y e.1 e.2 ≠ y z.1 z.2 := by
    intro eq
    have same : var n e.1 e.2 = var n z.1 z.2 := Nat.add_left_cancel eq
    have ⟨rows, cols⟩ := SatResolutionPigeonhole.var_injective_on_holes
      (mem_grid.mp he).2 (mem_grid.mp hz).2 same
    exact ne (Prod.ext rows cols)
  have gates : DratTrace base (cost + 4 * (grid n).length) (introduced ++ original) :=
    addGates x y (grid n) (gridNodup n) distinct disjoint proof fresh
  have preserve : original ⊆ introduced ++ original :=
    fun _ h => List.mem_append.mpr (.inr h)
  have inputs : Inputs n x y (introduced ++ original) := {
    oldRow := fun p hp => preserve (oldRows hp)
    oldCollision := fun p q h hp hq ne hh => (oldCollisions hp hq ne hh).mono preserve
    gate := fun p h hp hh _ mem => List.mem_append.mpr
      (.inl (gateMember (e := (p, h)) (mem_grid.mpr ⟨hp, hh⟩) mem)) }
  let jobs := collisionJobs n
  let pairsAdded := collisionsBlock x y jobs
  have collisions := addCollisions jobs (collisionJobsValid n) gates inputs
  have rows := addRows (pigeons n) (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h))
    collisions (inputs.mono (fun _ h => List.mem_append.mpr (.inr h)))
  have extracted : gridFormula y n ⊆ (pigeons n).reverse.map (row y n) ++
      (pairsAdded ++ (introduced ++ original)) := by
    intro c hc
    rcases List.mem_append.mp hc with rowClause | pairClause
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp rowClause
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩))
    · obtain ⟨⟨p, q, h⟩, job, rfl⟩ := List.mem_map.mp pairClause
      apply List.mem_append.mpr
      right
      apply List.mem_append.mpr
      left
      exact List.mem_flatMap.mpr ⟨(p, q, h), List.mem_reverse.mpr job, List.mem_cons_self⟩
  have result := DratTrace.delete rows extracted
  simpa [roundCost, jobs, Nat.add_assoc] using result

private theorem twicePairs (rows : List Nat) :
    2 * (pairs rows).length = rows.length * (rows.length - 1) := by
  induction rows with
  | nil => rfl
  | cons p tail ih =>
      simp only [pairs, List.length_append, List.length_map, List.length_cons,
        Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_sub_left_distrib, Nat.mul_one] at ih
      by_cases empty : tail.length = 0
      · simp [empty] at ih ⊢
        exact ih
      · have enough : tail.length ≤ tail.length * tail.length := by
          have positive : 1 ≤ tail.length := by omega
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left tail.length positive
        omega

theorem roundCostExact (n : Nat) : roundCost n = n ^ 3 + 5 * n ^ 2 + 5 * n + 1 := by
  have jobs : (collisionJobs n).length = (pairs (pigeons n)).length * n :=
    SatResolutionPigeonhole.flatMap_length _ _ _ (by intro ⟨p, q⟩ _; simp [holes])
  have pairsCount : 2 * (pairs (pigeons n)).length = (n + 1) * n := by
    simpa [pigeons] using twicePairs (pigeons n)
  have jobCount : 2 * (collisionJobs n).length = (n + 1) * n * n := by
    rw [jobs, ← Nat.mul_assoc, pairsCount]
  rw [roundCost, gridLength, jobCount]
  simp only [pigeons, List.length_range]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

def additionCount : Nat → Nat
  | 0 => 0
  | n + 1 => roundCost n + additionCount n

theorem refuteGrid {base : CNF} (n offset cost : Nat)
    (proof : DratTrace base cost (gridFormula (shift offset n) n)) :
    ∃ active, DratTrace base (cost + additionCount n) active ∧ [] ∈ active := by
  induction n generalizing offset cost with
  | zero =>
      exact ⟨_, proof, oldRows (p := 0) (by decide)⟩
  | succ n ih =>
      obtain ⟨active, trace, empty⟩ := ih (nextOffset offset (n + 1))
        (cost + roundCost n) (reduceGrid proof)
      exact ⟨active, by simpa [additionCount, Nat.add_assoc] using trace, empty⟩

/-- A full refutation of the original unary encoding. Its cost includes
    four definition clauses per new cell, two collision clauses per job,
    and one row clause per pigeon in every round. -/
theorem pigeonholeDrat (n : Nat) :
    ∃ active, DratTrace (formula n) (additionCount n) active ∧ [] ∈ active := by
  have eq : gridFormula (shift 0 n) n = formula n := by
    have same : shift 0 n = var n := by funext p h; simp [shift]
    rw [same, nativeFormula]
  have initial : DratTrace (formula n) 0 (gridFormula (shift 0 n) n) :=
    eq.symm ▸ DratTrace.start
  simpa only [Nat.zero_add] using refuteGrid n 0 0 initial

/-- The exact sum of Cook's round costs, written without fractions. -/
theorem additionCountClosed (n : Nat) :
    12 * additionCount n + 8 * n = 3 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [additionCount, roundCostExact]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul,
        Nat.mul_one, Nat.mul_assoc] at ih ⊢
      omega

/-- A simple quartic upper bound, including the boundary case n=0. -/
theorem additionCountQuartic (n : Nat) : additionCount n ≤ 12 * n ^ 4 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have upper : roundCost n ≤ 12 * (n + 1) ^ 3 := by
        rw [roundCostExact]
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul,
          Nat.mul_one, Nat.mul_assoc]
        omega
      have grows : n ^ 4 ≤ (n + 1) ^ 3 * n := by
        rw [Nat.pow_succ n 3]
        exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) 3)
      have sum : n ^ 4 + (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
        rw [Nat.pow_succ (n + 1) 3, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right grows _
      rw [additionCount]
      calc
        _ ≤ 12 * (n + 1) ^ 3 + 12 * n ^ 4 := Nat.add_le_add upper ih
        _ = 12 * (n ^ 4 + (n + 1) ^ 3) := by rw [Nat.mul_add, Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ sum

#print axioms reduceGrid
#print axioms roundCostExact
#print axioms pigeonholeDrat
#print axioms additionCountClosed
#print axioms additionCountQuartic

end SatResolutionCook
