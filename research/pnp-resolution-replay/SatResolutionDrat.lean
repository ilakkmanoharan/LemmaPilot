import SatResolutionRupAdditions

/-! A clause-set DRAT model with explicit RUP certificates and an explicit
pivot for RAT additions. The RAT test uses the asymmetric resolvent from
Cruz-Filipe, Heule, Hunt, Kaufmann and Schneider-Kamp's LRAT paper, §2. -/

namespace SatResolutionDrat

open SatResolutionCache (Literal Clause CNF)
open SatResolutionRup (flip Tautological rejected Propagates coveredByPivot)
open SatResolutionRupAdditions (Conflict Survives keep project projectCNF mem_keep
  projectWitness keepTautological projectConflict)
open SatResolutionPigeonhole (Satisfies)

def Rup (f : CNF) (c : Clause) : Prop :=
  Tautological c ∨ Conflict f c

def asymmetric (pivot : Literal) (c d : Clause) : Clause :=
  c ++ d.filter (· != flip pivot)

def RatOn (f : CNF) (c : Clause) (pivot : Literal) : Prop :=
  pivot ∈ c ∧ ∀ d ∈ f, flip pivot ∈ d → Rup f (asymmetric pivot c d)

inductive DratTrace (base : CNF) : Nat → CNF → Prop
  | start : DratTrace base 0 base
  | delete {cost : Nat} {active kept : CNF} :
      DratTrace base cost active → kept ⊆ active → DratTrace base cost kept
  | rup {cost : Nat} {active : CNF} {c : Clause} :
      DratTrace base cost active → Rup active c → DratTrace base (cost + 1) (c :: active)
  | rat {cost : Nat} {active : CNF} {c : Clause} {pivot : Literal} :
      DratTrace base cost active → RatOn active c pivot → DratTrace base (cost + 1) (c :: active)

def Falsifies (assignment : Nat → Bool) (c : Clause) : Prop :=
  ∀ l ∈ c, assignment l.1 ≠ l.2

private theorem falsifiesCons {assignment : Nat → Bool} {l : Literal} {c : Clause}
    (head : assignment l.1 ≠ l.2) (rest : Falsifies assignment c) :
    Falsifies assignment (l :: c) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact head
  · exact rest x hx

private theorem flipFalse {assignment : Nat → Bool} {l : Literal}
    (trueLit : assignment l.1 = l.2) : assignment (flip l).1 ≠ (flip l).2 := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [SatResolutionRup.flip] at trueLit ⊢ <;> simp [trueLit]

private theorem propagationSound {f : CNF} {guard units : Clause} {assignment : Nat → Bool}
    (run : Propagates f guard units) (model : Satisfies f assignment)
    (assumptions : Falsifies assignment guard) : Falsifies assignment (rejected guard units) := by
  induction run with
  | nil => exact assumptions
  | @unit prior l reason _ member _ sub _ _ ih =>
      obtain ⟨lit, mem, yes⟩ := model reason member
      have trueLit : assignment l.1 = l.2 := by
        rcases List.mem_cons.mp (sub mem) with rfl | earlier
        · exact yes
        · exact False.elim (ih lit earlier yes)
      exact falsifiesCons (flipFalse trueLit) ih

theorem rupSound {f : CNF} {c : Clause} {assignment : Nat → Bool}
    (check : Rup f c) (model : Satisfies f assignment) :
    ∃ l ∈ c, assignment l.1 = l.2 := by
  classical
  apply Classical.byContradiction
  intro no
  have falseClause : Falsifies assignment c := fun l hl yes => no ⟨l, hl, yes⟩
  rcases check with ⟨l, mem, opposite⟩ | ⟨units, run, conflict, inFormula, sub⟩
  · have neither := falseClause l mem
    have neitherFlip := falseClause (flip l) opposite
    rcases l with ⟨v, b⟩
    cases b <;> cases value : assignment v <;>
      simp [SatResolutionRup.flip, value] at neither neitherFlip
  · obtain ⟨l, hl, yes⟩ := model conflict inFormula
    exact propagationSound run model falseClause l (sub hl) yes

def repair (assignment : Nat → Bool) (pivot : Literal) (v : Nat) : Bool :=
  if v = pivot.1 then pivot.2 else assignment v

private theorem repairOnlyLosesComplement {assignment : Nat → Bool} {pivot l : Literal}
    (before : assignment l.1 = l.2) (after : repair assignment pivot l.1 ≠ l.2) :
    l = flip pivot := by
  by_cases same : l.1 = pivot.1
  · apply Prod.ext
    · exact same
    · have differs : pivot.2 ≠ l.2 := by simpa [repair, same] using after
      rcases l with ⟨lv, lb⟩
      rcases pivot with ⟨pv, pb⟩
      cases lb <;> cases pb <;> simp_all [SatResolutionRup.flip]
  · exact False.elim (after (by simpa [repair, same] using before))

/-- A RAT step may have to repair a satisfying assignment by flipping its
    pivot, in contrast to a RUP step, which retains the original model. -/
theorem ratPreservesSatisfiability {f : CNF} {c : Clause} {pivot : Literal}
    (check : RatOn f c pivot) (assignment : Nat → Bool) (model : Satisfies f assignment) :
    ∃ updated, Satisfies (c :: f) updated := by
  classical
  by_cases already : ∃ l ∈ c, assignment l.1 = l.2
  · refine ⟨assignment, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | original
    · exact already
    · exact model d original
  · refine ⟨repair assignment pivot, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | original
    · exact ⟨pivot, check.1, by simp [repair]⟩
    · apply Classical.byContradiction
      intro no
      obtain ⟨l, hl, before⟩ := model d original
      have lost := repairOnlyLosesComplement before (fun yes => no ⟨l, hl, yes⟩)
      have conflict := check.2 d original (lost ▸ hl)
      obtain ⟨u, hu, trueBefore⟩ := rupSound conflict model
      rcases List.mem_append.mp hu with inC | inD
      · exact already ⟨u, inC, trueBefore⟩
      · obtain ⟨member, different⟩ := List.mem_filter.mp inD
        have lostAgain := repairOnlyLosesComplement trueBefore (fun yes => no ⟨u, member, yes⟩)
        simp [lostAgain] at different

theorem dratPreservesSatisfiability {base active : CNF} {cost : Nat}
    (proof : DratTrace base cost active) (satisfiable : ∃ assignment, Satisfies base assignment) :
    ∃ assignment, Satisfies active assignment := by
  induction proof with
  | start => exact satisfiable
  | delete _ contained ih =>
      obtain ⟨model, holds⟩ := ih
      exact ⟨model, fun c mem => holds c (contained mem)⟩
  | rup _ check ih =>
      obtain ⟨model, holds⟩ := ih
      refine ⟨model, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | original
      · exact rupSound check holds
      · exact holds d original
  | rat _ check ih =>
      obtain ⟨model, holds⟩ := ih
      exact ratPreservesSatisfiability check model holds

theorem projectRup {variables : Nat} {f : CNF} {c : Clause}
    (survives : Survives variables c) (check : Rup f c) :
    Rup (projectCNF variables f) (keep variables c) :=
  check.elim (fun taut => .inl (keepTautological survives taut))
    (fun conflict => .inr (projectConflict survives conflict))

private theorem asymmetricSurvives {variables : Nat} {pivot : Literal} {c d : Clause}
    (hc : Survives variables c) (hd : Survives variables d) :
    Survives variables (asymmetric pivot c d) := by
  intro l hl fixed
  rcases List.mem_append.mp hl with left | right
  · exact hc l left fixed
  · exact hd l (List.mem_filter.mp right).1 fixed

private theorem keepAsymmetric (variables : Nat) (pivot : Literal) (c d : Clause) :
    keep variables (asymmetric pivot c d) =
      asymmetric pivot (keep variables c) (keep variables d) := by
  simp only [asymmetric, keep, List.filter_append, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro l _
  exact Bool.and_comm _ _

/-- RAT commutes with the fresh-variable restriction as long as the pivot
    is among the retained variables. -/
theorem projectRatOn {variables : Nat} {f : CNF} {c : Clause} {pivot : Literal}
    (hc : Survives variables c) (inside : pivot.1 < variables) (check : RatOn f c pivot) :
    RatOn (projectCNF variables f) (keep variables c) pivot := by
  refine ⟨mem_keep.mpr ⟨check.1, inside⟩, ?_⟩
  intro d hd opposite
  obtain ⟨original, member, survives, rfl⟩ := projectWitness hd
  have witness := check.2 original member (mem_keep.mp opposite).1
  have restricted := projectRup (asymmetricSurvives hc survives) witness
  simpa only [keepAsymmetric] using restricted

/-- If no input clause contains the complementary pivot, the RAT test has
    no obligations. A fresh pivot is one way to satisfy this condition. -/
theorem vacuousRat {f : CNF} {c : Clause} {pivot : Literal}
    (mem : pivot ∈ c) (absent : ∀ d ∈ f, flip pivot ∉ d) : RatOn f c pivot :=
  ⟨mem, fun d hd opposite => False.elim (absent d hd opposite)⟩

def Fresh (f : CNF) (index : Nat) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.1 ≠ index

private theorem pivotAbsent {f : CNF} {c : Clause} {z : Nat} {polarity : Bool}
    (fresh : Fresh f z) (hc : c ∈ f) :
    flip (z, polarity) ∉ c := by
  intro opposite
  exact fresh c hc _ opposite rfl

/-- Add a pivot clause after some already introduced extension clauses.
    Clauses from the old formula have no occurrences of the new variable. -/
private theorem extensionRat {f inserted : CNF} {z : Nat} {polarity : Bool} {c : Clause}
    (fresh : Fresh f z) (present : (z, polarity) ∈ c)
    (blocked : ∀ d ∈ inserted, flip (z, polarity) ∈ d →
      Tautological (asymmetric (z, polarity) c d)) :
    RatOn (inserted ++ f) c (z, polarity) := by
  refine ⟨present, fun d hd opposite => ?_⟩
  rcases List.mem_append.mp hd with earlier | original
  · exact .inl (blocked d earlier opposite)
  · exact False.elim (pivotAbsent fresh original opposite)

private theorem asymmetricBlocked {pivot a : Literal} {c d : Clause}
    (positive : a ∈ c) (negative : flip a ∈ d) (different : a ≠ pivot) :
    Tautological (asymmetric pivot c d) := by
  refine ⟨a, List.mem_append.mpr (.inl positive), List.mem_append.mpr (.inr ?_)⟩
  apply List.mem_filter.mpr
  refine ⟨negative, ?_⟩
  have ne : flip a ≠ flip pivot := fun eq => different (by
    simpa only [SatResolutionRup.flip_flip] using congrArg SatResolutionRup.flip eq)
  simp [ne]

/-- Three clauses define a fresh variable z as the conjunction of two literals.
    The list is in reverse addition order. -/
def andGate (z : Nat) (a b : Literal) : CNF :=
  [[(z, true), flip a, flip b], [(z, false), b], [(z, false), a]]

theorem introduceAnd {base active : CNF} {cost z : Nat} {a b : Literal}
    (prior : DratTrace base cost active) (fresh : Fresh active z)
    (aOld : a.1 ≠ z) (bOld : b.1 ≠ z) :
    DratTrace base (cost + 3) (andGate z a b ++ active) := by
  let u : Clause := [(z, false), a]
  let v : Clause := [(z, false), b]
  let w : Clause := [(z, true), flip a, flip b]
  have first : RatOn active u (z, false) :=
    vacuousRat (by simp [u]) (fun _ mem => pivotAbsent fresh mem)
  have second : RatOn (u :: active) v (z, false) := by
    apply vacuousRat (by simp [v])
    intro d hd
    rcases List.mem_cons.mp hd with rfl | old
    · have ne : (z, true) ≠ a := fun eq => aOld (congrArg Prod.fst eq).symm
      simp [u, SatResolutionRup.flip, ne]
    · exact pivotAbsent fresh old
  have third : RatOn (v :: u :: active) w (z, true) := by
    apply extensionRat (inserted := [v, u]) fresh (by simp [w])
    intro d hd _
    rcases (show d = v ∨ d = u by simpa using hd) with rfl | rfl
    · apply asymmetricBlocked (a := flip b)
      · simp [w]
      · simp [v]
      · exact fun eq => bOld (congrArg Prod.fst eq)
    · apply asymmetricBlocked (a := flip a)
      · simp [w]
      · simp [u]
      · exact fun eq => aOld (congrArg Prod.fst eq)
  exact .rat (.rat (.rat prior first) second) third

/-- Four clauses for the gate y = a ∨ (b ∧ c) used in Cook's
    pigeonhole construction. The clauses are in reverse addition order. -/
def cookGate (y : Nat) (a b c : Literal) : CNF :=
  [[(y, true), flip b, flip c], [(y, true), flip a],
    [(y, false), a, c], [(y, false), a, b]]

theorem introduceCookGate {base active : CNF} {cost y : Nat} {a b c : Literal}
    (prior : DratTrace base cost active) (fresh : Fresh active y)
    (aOld : a.1 ≠ y) (bOld : b.1 ≠ y) (cOld : c.1 ≠ y) :
    DratTrace base (cost + 4) (cookGate y a b c ++ active) := by
  let u : Clause := [(y, false), a, b]
  let v : Clause := [(y, false), a, c]
  let w : Clause := [(y, true), flip a]
  let x : Clause := [(y, true), flip b, flip c]
  have first : RatOn active u (y, false) :=
    vacuousRat (by simp [u]) (fun _ mem => pivotAbsent fresh mem)
  have second : RatOn (u :: active) v (y, false) := by
    apply vacuousRat (by simp [v])
    intro d hd
    rcases List.mem_cons.mp hd with rfl | old
    · have neA : (y, true) ≠ a := fun eq => aOld (congrArg Prod.fst eq).symm
      have neB : (y, true) ≠ b := fun eq => bOld (congrArg Prod.fst eq).symm
      simp [u, SatResolutionRup.flip, neA, neB]
    · exact pivotAbsent fresh old
  have third : RatOn (v :: u :: active) w (y, true) := by
    apply extensionRat (inserted := [v, u]) fresh (by simp [w])
    intro d hd _
    have repeated : a ∈ d := by
      rcases (show d = v ∨ d = u by simpa using hd) with rfl | rfl
      · simp [v]
      · simp [u]
    exact asymmetricBlocked (a := flip a) (by simp [w]) (by simpa using repeated)
      (fun eq => aOld (congrArg Prod.fst eq))
  have fourth : RatOn (w :: v :: u :: active) x (y, true) := by
    apply extensionRat (inserted := [w, v, u]) fresh (by simp [x])
    intro d hd opposite
    rcases (show d = w ∨ d = v ∨ d = u by simpa using hd) with rfl | rfl | rfl
    · simp [w, SatResolutionRup.flip] at opposite
      exact False.elim (aOld opposite.1.symm)
    · exact asymmetricBlocked (a := flip c) (by simp [x]) (by simp [v])
        (fun eq => cOld (congrArg Prod.fst eq))
    · exact asymmetricBlocked (a := flip b) (by simp [x]) (by simp [u])
        (fun eq => bOld (congrArg Prod.fst eq))
  exact .rat (.rat (.rat (.rat prior first) second) third) fourth

open SatResolutionSlice (resolvent)

theorem resolventRup {f : CNF} {p q : Clause} {v : Nat}
    (hp : p ∈ f) (hq : q ∈ f) (positive : (v, true) ∈ p) :
    Rup f (resolvent v p q) := by
  classical
  let c := resolvent v p q
  have pSub : p ⊆ (v, true) :: c :=
    coveredByPivot _ (fun _ h => List.mem_append.mpr (.inl h))
  have qSub : q ⊆ (v, false) :: c :=
    coveredByPivot _ (fun _ h => List.mem_append.mpr (.inr h))
  by_cases taut : Tautological c
  · exact .inl taut
  · by_cases hasPos : (v, true) ∈ c
    · exact .inr ⟨[], .nil, p, hp, fun _ hl =>
        (List.mem_cons.mp (pSub hl)).elim (fun eq => eq ▸ hasPos) id⟩
    · by_cases hasNeg : (v, false) ∈ c
      · exact .inr ⟨[], .nil, q, hq, fun _ hl =>
          (List.mem_cons.mp (qSub hl)).elim (fun eq => eq ▸ hasNeg) id⟩
      · exact .inr ⟨[(v, true)], .unit .nil hp positive pSub hasPos hasNeg, q, hq, qSub⟩

/-- Extended resolution with three-clause conjunction definitions.
    The budget charges actual clauses added, including gate definitions. -/
inductive ExtendedTrace (base : CNF) : Nat → CNF → Prop
  | start : ExtendedTrace base 0 base
  | resolution {cost : Nat} {active : CNF} {p q : Clause} {pivot : Nat} :
      ExtendedTrace base cost active → p ∈ active → q ∈ active →
      (pivot, true) ∈ p → (pivot, false) ∈ q →
      ExtendedTrace base (cost + 1) (resolvent pivot p q :: active)
  | extension {cost : Nat} {active : CNF} {z : Nat} {a b : Literal} :
      ExtendedTrace base cost active → Fresh active z → a.1 ≠ z → b.1 ≠ z →
      ExtendedTrace base (cost + 3) (andGate z a b ++ active)

theorem extendedResolutionToDrat {base active : CNF} {cost : Nat}
    (proof : ExtendedTrace base cost active) : DratTrace base cost active := by
  induction proof with
  | start => exact .start
  | resolution _ hp hq positive _ ih => exact .rup ih (resolventRup hp hq positive)
  | extension _ fresh aOld bOld ih => exact introduceAnd ih fresh aOld bOld

/-- A bound on extended-resolution refutations transfers to DRAT with
    the same count when extension clauses are counted individually. -/
theorem pigeonholeDratUpperOfExtended (budget : Nat → Nat)
    (source : ∀ n, ∃ cost active, ExtendedTrace (SatResolutionPigeonhole.formula n) cost active ∧
      cost ≤ budget n ∧ [] ∈ active) :
    ∀ n, ∃ cost active, DratTrace (SatResolutionPigeonhole.formula n) cost active ∧
      cost ≤ budget n ∧ [] ∈ active := by
  intro n
  obtain ⟨cost, active, proof, bound, empty⟩ := source n
  exact ⟨cost, active, extendedResolutionToDrat proof, bound, empty⟩

def DratAddition (f : CNF) (c : Clause) : Prop :=
  Rup f c ∨ ∃ pivot, RatOn f c pivot

/-- With a fresh positive pivot the original addition is legal, yet
    fixing fresh variables to false projects it to an illegal addition
    with a retained, nonempty clause. -/
theorem freshPivotBreaksProjection :
    RatOn [[(0, false)]] [(1, true), (0, true)] (1, true) ∧
    projectCNF 1 [[(0, false)]] = [[(0, false)]] ∧
    project 1 [(1, true), (0, true)] = some [(0, true)] ∧
    ¬ DratAddition [[(0, false)]] [(0, true)] := by
  classical
  have live0 : Survives 1 [(0, false)] := by
    intro l hl outside
    have eq : l = (0, false) := by simpa using hl
    subst l
    omega
  have live1 : Survives 1 [(1, true), (0, true)] := by
    intro l hl _
    rcases (show l = (1, true) ∨ l = (0, true) by simpa using hl) with rfl | rfl <;> rfl
  have model : Satisfies [[(0, false)]] (fun _ => false) := by
    intro c hc
    have eq : c = [(0, false)] := by simpa using hc
    subst c
    exact ⟨(0, false), by simp, rfl⟩
  have noRup : ¬ Rup [[(0, false)]] [(0, true)] := by
    intro check
    obtain ⟨l, hl, yes⟩ := rupSound check model
    have eq : l = (0, true) := by simpa using hl
    subst l
    contradiction
  refine ⟨vacuousRat (by simp) ?_, ?_, ?_, ?_⟩
  · intro d hd
    have eq : d = [(0, false)] := by simpa using hd
    simp [eq, SatResolutionRup.flip]
  · simp [projectCNF, project, live0, keep]
  · simp [project, live1, keep]
  · rintro (rup | ⟨pivot, rat⟩)
    · exact noRup rup
    · have eq : pivot = (0, true) := by simpa using rat.1
      subst pivot
      apply noRup
      have check := rat.2 [(0, false)] (by simp) (by simp [SatResolutionRup.flip])
      simpa [asymmetric, SatResolutionRup.flip] using check

#print axioms projectRatOn
#print axioms freshPivotBreaksProjection
#print axioms dratPreservesSatisfiability
#print axioms introduceCookGate
#print axioms extendedResolutionToDrat
#print axioms pigeonholeDratUpperOfExtended

end SatResolutionDrat
