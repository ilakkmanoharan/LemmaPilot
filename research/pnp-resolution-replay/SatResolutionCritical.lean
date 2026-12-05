import SatResolutionPigeonhole

/-! Critical assignments and the width step in the Beame–Pitassi
presentation of the pigeonhole resolution lower bound. -/

namespace SatResolutionCritical

open SatResolutionCache (Literal Clause CNF)
open SatResolutionPigeonhole (pigeons holes var formula)
open SatResolutionSlice (PureTrace resolvent)

abbrev Edge := Nat × Nat
abbrev PositiveClause := List Edge

/-- A placement uses n as the marker for the omitted pigeon. -/
structure Critical (n omitted : Nat) (place : Nat → Nat) : Prop where
  omittedInRange : omitted ≤ n
  omittedAt : place omitted = n
  placed : ∀ p ≤ n, p ≠ omitted → place p < n
  injective : ∀ p ≤ n, ∀ q ≤ n, p ≠ omitted → q ≠ omitted →
    place p = place q → p = q
  onto : ∀ h < n, ∃ p, p ≤ n ∧ p ≠ omitted ∧ place p = h

def standard (omitted p n : Nat) : Nat :=
  if p < omitted then p else if p = omitted then n else p - 1

theorem criticalExists {n i : Nat} (hi : i ≤ n) :
    ∃ place, Critical n i place := by
  refine ⟨fun p => standard i p n, ⟨hi, by simp [standard], ?_, ?_, ?_⟩⟩
  · intro p hp ne
    unfold standard
    split <;> simp_all <;> omega
  · intro p hp q hq pn qn eq
    simp only [standard, if_neg pn, if_neg qn] at eq
    split at eq <;> split at eq <;> omega
  · intro h hh
    by_cases below : h < i
    · exact ⟨h, by omega, by omega, by simp [standard, below]⟩
    · exact ⟨h + 1, by omega, by omega, by simp [standard, show ¬h + 1 < i by omega,
        show h + 1 ≠ i by omega]⟩

def swap (n i j : Nat) (place : Nat → Nat) (p : Nat) : Nat :=
  if p = i then place j else if p = j then n else place p

theorem Critical.swapOmitted {n i j : Nat} {place : Nat → Nat}
    (old : Critical n i place) (hj : j ≤ n) (ne : j ≠ i) :
    Critical n j (swap n i j place) := by
  have inverseNe : i ≠ j := Ne.symm ne
  refine ⟨hj, by simp [swap, ne], ?_, ?_, ?_⟩
  · intro p hp pn
    by_cases pi : p = i
    · simp [swap, pi, old.placed j hj ne]
    · simpa [swap, pi, pn] using old.placed p hp pi
  · intro p hp q hq pn qn eq
    by_cases pi : p = i <;> by_cases qi : q = i
    · exact pi.trans qi.symm
    · simp [swap, pi, qi, qn] at eq
      exact False.elim (qn (old.injective j hj q hq ne qi eq).symm)
    · simp [swap, pi, qi, pn] at eq
      exact False.elim (pn (old.injective p hp j hj pi ne eq))
    · simp [swap, pi, qi, pn, qn] at eq
      exact old.injective p hp q hq pi qi eq
  · intro h hh
    obtain ⟨p, hp, pn, atHole⟩ := old.onto h hh
    by_cases pj : p = j
    · exact ⟨i, old.omittedInRange, inverseNe, by simpa [swap, pj] using atHole⟩
    · exact ⟨p, hp, pj, by simpa [swap, pn, pj] using atHole⟩

def Hits (n : Nat) (place : Nat → Nat) (c : PositiveClause) : Prop :=
  ∃ e ∈ c, e.2 < n ∧ place e.1 = e.2

def Bad (n : Nat) (c : PositiveClause) (i : Nat) : Prop :=
  ∃ place, Critical n i place ∧ ¬ Hits n place c

theorem emptyBad {n i : Nat} (hi : i ≤ n) : Bad n [] i := by
  obtain ⟨place, critical⟩ := criticalExists hi
  exact ⟨place, critical, by simp [Hits]⟩

/-- If omitting i can falsify a monotone clause but omitting j cannot,
    moving j's hole to i exposes the literal (i, place j). -/
theorem edgeOfSwap {n i j : Nat} {place : Nat → Nat} {c : PositiveClause}
    (old : Critical n i place) (falseBefore : ¬ Hits n place c)
    (hj : j ≤ n) (good : ¬ Bad n c j) :
    (i, place j) ∈ c := by
  classical
  have ne : j ≠ i := by
    rintro rfl
    exact good ⟨place, old, falseBefore⟩
  have hit : Hits n (swap n i j place) c := by
    apply Classical.byContradiction
    intro absent
    exact good ⟨_, old.swapOmitted hj ne, absent⟩
  obtain ⟨⟨p,h⟩, mem, inHole, placed⟩ := hit
  by_cases pi : p = i
  · subst p
    have eq : place j = h := by simpa [swap] using placed
    simpa [eq] using mem
  · by_cases pj : p = j
    · have eq : n = h := by simpa [swap, pj, ne] using placed
      omega
    · exact False.elim (falseBefore ⟨(p, h), mem, inHole, by simpa [swap, pi, pj] using placed⟩)

noncomputable def badRows (n : Nat) (c : PositiveClause) : List Nat := by
  classical
  exact (pigeons n).filter fun i => decide (Bad n c i)

noncomputable def goodRows (n : Nat) (c : PositiveClause) : List Nat := by
  classical
  exact (pigeons n).filter fun i => decide (¬ Bad n c i)

theorem mem_badRows {n i : Nat} {c : PositiveClause} :
    i ∈ badRows n c ↔ i ≤ n ∧ Bad n c i := by
  classical
  simp [badRows, pigeons, Nat.lt_succ_iff]

theorem mem_goodRows {n i : Nat} {c : PositiveClause} :
    i ∈ goodRows n c ↔ i ≤ n ∧ ¬ Bad n c i := by
  classical
  simp [goodRows, pigeons, Nat.lt_succ_iff]

private theorem rows_partition (n : Nat) (c : PositiveClause) :
    (badRows n c).length + (goodRows n c).length = n + 1 := by
  classical
  have count (xs : List Nat) :
      (xs.filter fun i => decide (Bad n c i)).length +
        (xs.filter fun i => decide (¬ Bad n c i)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [decide_not] at ih
        by_cases hb : Bad n c x <;> simp [hb] <;> omega
  simpa [badRows, goodRows, pigeons] using count (pigeons n)

private noncomputable def picked (n : Nat) (c : PositiveClause) (i : Nat) : Nat → Nat := by
  classical
  exact if bad : Bad n c i then bad.choose else fun _ => n

private theorem picked_spec {n i : Nat} {c : PositiveClause} (bad : Bad n c i) :
    Critical n i (picked n c i) ∧ ¬ Hits n (picked n c i) c := by
  classical
  simpa [picked, bad] using bad.choose_spec

private theorem allEdges {n : Nat} {c : PositiveClause} (bs : List Nat)
    (badOnly : bs ⊆ badRows n c) (unique : bs.Nodup) :
    ∃ edges : List Edge, edges.Nodup ∧ edges ⊆ c ∧
      edges.length = bs.length * (goodRows n c).length ∧
      ∀ e ∈ edges, e.1 ∈ bs := by
  induction bs with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | cons i rest ih =>
      have bad := (mem_badRows.mp (badOnly List.mem_cons_self)).2
      have ⟨critical, rejects⟩ := picked_spec bad
      have ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
      obtain ⟨tail, tailNoDup, tailSound, tailLen, tailRows⟩ :=
        ih (fun _ h => badOnly (List.mem_cons_of_mem _ h)) tailUnique
      let row := (goodRows n c).map fun j => (i, picked n c i j)
      have rowSound : row ⊆ c := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        have ⟨inRange, good⟩ := mem_goodRows.mp hj
        exact edgeOfSwap critical rejects inRange good
      have rowNoDup : row.Nodup := by
        have goodNoDup : (goodRows n c).Nodup :=
          List.filter_sublist.nodup List.nodup_range
        change ((goodRows n c).map fun j => (i, picked n c i j)).Nodup
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        apply (List.nodup_iff_pairwise_ne.mp goodNoDup).imp_of_mem
        intro j k hj hk ne eq
        have ⟨hjBound, hjGood⟩ := mem_goodRows.mp hj
        have ⟨hkBound, hkGood⟩ := mem_goodRows.mp hk
        exact ne (critical.injective j hjBound k hkBound
          (fun h => hjGood (h.symm ▸ bad)) (fun h => hkGood (h.symm ▸ bad)) (congrArg Prod.snd eq))
      refine ⟨row ++ tail, List.nodup_append.mpr ⟨rowNoDup, tailNoDup, ?_⟩, ?_, ?_, ?_⟩
      · intro a ha b hb eq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
        apply fresh
        have first : i = b.1 := congrArg Prod.fst eq
        rw [first]
        exact tailRows b hb
      · intro e he
        exact (List.mem_append.mp he).elim (fun h => rowSound h) (fun h => tailSound h)
      · simp [row, tailLen, Nat.add_mul, Nat.add_comm]
      · intro e he
        rcases List.mem_append.mp he with hr | ht
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (tailRows e ht)

theorem widthFromBadRows (n : Nat) (c : PositiveClause) :
    (badRows n c).length * (n + 1 - (badRows n c).length) ≤ c.eraseDups.length := by
  have unique : (badRows n c).Nodup := List.filter_sublist.nodup List.nodup_range
  obtain ⟨edges, noDup, subset, len, _⟩ := allEdges (badRows n c) (fun _ h => h) unique
  have count := rows_partition n c
  have good : (goodRows n c).length = n + 1 - (badRows n c).length := by omega
  rw [← good, ← len]
  exact noDup.length_le_of_subset (fun _ h => List.mem_eraseDups.mpr (subset h))

def literalTrue (n : Nat) (place : Nat → Nat) (l : Literal) : Prop :=
  ((l.1 / n ≤ n ∧ place (l.1 / n) = l.1 % n) ↔ l.2 = true)

def ClauseTrue (n : Nat) (place : Nat → Nat) (c : Clause) : Prop :=
  ∃ l ∈ c, literalTrue n place l

/-- On a critical assignment, a negative literal says that some other
    pigeon occupies the same hole. -/
def expandLiteral (n : Nat) (l : Literal) : PositiveClause :=
  if l.2 then
    if l.1 / n ≤ n then [(l.1 / n, l.1 % n)] else []
  else
    ((pigeons n).filter (· != l.1 / n)).map (·, l.1 % n)

def expand (n : Nat) (c : Clause) : PositiveClause := c.flatMap (expandLiteral n)

theorem expandLiteral_correct {n i : Nat} {place : Nat → Nat} (hn : 0 < n)
    (critical : Critical n i place) (l : Literal) :
    Hits n place (expandLiteral n l) ↔ literalTrue n place l := by
  rcases l with ⟨v, b⟩
  have hole : v % n < n := Nat.mod_lt _ hn
  cases b with
  | true =>
      by_cases row : v / n ≤ n <;> simp [expandLiteral, literalTrue, Hits, row, hole]
  | false =>
      simp only [literalTrue, Bool.false_eq_true, iff_false]
      constructor
      · rintro ⟨⟨p, h⟩, mem, _, assigned⟩ ⟨row, placed⟩
        simp only [expandLiteral, Bool.false_eq_true, if_false] at mem
        obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
        cases eq
        have ⟨qInRange, diff⟩ := List.mem_filter.mp hq
        have pBound : p ≤ n := by simpa [pigeons, Nat.lt_succ_iff] using qInRange
        have pNe : p ≠ i := by
          intro e
          subst p
          change place i = v % n at assigned
          rw [critical.omittedAt] at assigned
          omega
        have vNe : v / n ≠ i := by
          intro e
          rw [e, critical.omittedAt] at placed
          omega
        have same := critical.injective p pBound (v / n) row pNe vNe (assigned.trans placed.symm)
        simp [same] at diff
      · intro falsePositive
        obtain ⟨q, qBound, _, assigned⟩ := critical.onto (v % n) hole
        have diff : q ≠ v / n := by
          intro eq
          subst q
          exact falsePositive ⟨qBound, assigned⟩
        have mem : q ∈ (pigeons n).filter (· != v / n) :=
          List.mem_filter.mpr ⟨by simpa [pigeons, Nat.lt_succ_iff] using qBound, by simp [diff]⟩
        exact ⟨(q, v % n), List.mem_map.mpr ⟨q, mem, rfl⟩, hole, assigned⟩

theorem expand_correct {n i : Nat} {place : Nat → Nat} (hn : 0 < n)
    (critical : Critical n i place) (c : Clause) :
    Hits n place (expand n c) ↔ ClauseTrue n place c := by
  constructor
  · intro ⟨e, he, hh, filled⟩
    obtain ⟨l, hl, edge⟩ := List.mem_flatMap.mp he
    exact ⟨l, hl, (expandLiteral_correct hn critical l).mp ⟨e, edge, hh, filled⟩⟩
  · intro ⟨l, hl, trueLit⟩
    obtain ⟨e, edge, hh, filled⟩ := (expandLiteral_correct hn critical l).mpr trueLit
    exact ⟨e, List.mem_flatMap.mpr ⟨l, hl, edge⟩, hh, filled⟩

private theorem resolutionSound {n : Nat} {place : Nat → Nat} {p q : Clause} {v : Nat} :
    ClauseTrue n place p → ClauseTrue n place q → ClauseTrue n place (resolvent v p q) := by
  classical
  intro ⟨l, hl, trueL⟩ ⟨r, hr, trueR⟩
  by_cases pos : l = (v, true)
  · subst l
    have notNeg : r ≠ (v, false) := by
      intro eq
      subst r
      simp [literalTrue] at trueL trueR
      exact trueR trueL.1 trueL.2
    exact ⟨r, List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hr, by simp [notNeg]⟩)), trueR⟩
  · exact ⟨l, List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hl, by simp [pos]⟩)), trueL⟩

theorem badResolution {n i : Nat} (hn : 0 < n) (v : Nat) (p q : Clause)
    (bad : Bad n (expand n (resolvent v p q)) i) :
    Bad n (expand n p) i ∨ Bad n (expand n q) i := by
  classical
  obtain ⟨place, critical, rejects⟩ := bad
  by_cases hit : Hits n place (expand n p)
  · right
    refine ⟨place, critical, ?_⟩
    intro hitQ
    apply rejects
    apply (expand_correct hn critical _).mpr
    exact resolutionSound ((expand_correct hn critical _).mp hit)
      ((expand_correct hn critical _).mp hitQ)
  · exact .inl ⟨place, critical, hit⟩

private theorem divModVar {n p h : Nat} (hh : h < n) :
    var n p h / n = p ∧ var n p h % n = h := by
  have hn : 0 < n := by omega
  constructor
  · rw [var, Nat.mul_comm p n, Nat.mul_add_div hn, Nat.div_eq_of_lt hh, Nat.add_zero]
  · change (p * n + h) % n = h
    rw [Nat.mul_comm p n, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]

private theorem initialBad {n i : Nat} (hn : 0 < n) {c : Clause} (mem : c ∈ formula n)
    (bad : Bad n (expand n c) i) :
    c ∈ SatResolutionPigeonhole.positiveClauses n ∧
      c = (holes n).map (fun h => (var n i h, true)) := by
  obtain ⟨place, critical, rejects⟩ := bad
  have falseClause : ¬ ClauseTrue n place c := fun h => rejects ((expand_correct hn critical c).mpr h)
  rcases List.mem_append.mp mem with pos | neg
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp pos
    refine ⟨pos, ?_⟩
    have bound : p ≤ n := by simpa [pigeons, Nat.lt_succ_iff] using hp
    by_cases eq : p = i
    · simp [eq]
    · exfalso
      have hh := critical.placed p bound eq
      apply falseClause
      refine ⟨(var n p (place p), true),
        List.mem_map.mpr ⟨place p, List.mem_range.mpr hh, rfl⟩, ?_⟩
      have ⟨quotient, remainder⟩ := divModVar (p := p) hh
      simp [literalTrue, quotient, remainder, bound]
  · obtain ⟨⟨p,q⟩, pair, captured⟩ := List.mem_flatMap.mp neg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp captured
    have hole : h < n := List.mem_range.mp hh
    have ⟨pDiv, pMod⟩ := divModVar (p := p) hole
    have ⟨qDiv, qMod⟩ := divModVar (p := q) hole
    have distinct {xs : List Nat} (noDup : xs.Nodup)
        (entry : (p, q) ∈ SatResolutionPigeonhole.pairs xs) : p ≠ q := by
      induction xs with
      | nil => simp [SatResolutionPigeonhole.pairs] at entry
      | cons x xs ih =>
          have ⟨fresh, tail⟩ := List.nodup_cons.mp noDup
          rcases List.mem_append.mp entry with head | rest
          · obtain ⟨y, hy, eq⟩ := List.mem_map.mp head
            cases eq
            exact fun h => fresh (h ▸ hy)
          · exact ih tail rest
    have ne := distinct List.nodup_range pair
    exfalso
    apply falseClause
    by_cases pYes : p ≤ n ∧ place p = h
    · refine ⟨(var n q h, false), by simp, ?_⟩
      simp only [literalTrue, qDiv, qMod, Bool.false_eq_true, iff_false]
      intro qYes
      have pi : p ≠ i := fun e => by rw [e, critical.omittedAt] at pYes; omega
      have qi : q ≠ i := fun e => by rw [e, critical.omittedAt] at qYes; omega
      exact ne (critical.injective p pYes.1 q qYes.1 pi qi (pYes.2.trans qYes.2.symm))
    · exact ⟨(var n p h, false), by simp, by simpa [literalTrue, pDiv, pMod] using pYes⟩

theorem initialBadCount {n : Nat} (hn : 0 < n) {c : Clause} (mem : c ∈ formula n) :
    (badRows n (expand n c)).length ≤ 1 := by
  classical
  by_cases any : ∃ i, i ∈ badRows n (expand n c)
  · obtain ⟨i, hi⟩ := any
    have ⟨_, shape⟩ := initialBad hn mem (mem_badRows.mp hi).2
    have covered : badRows n (expand n c) ⊆ [i] := by
      intro j hj
      have ⟨_, other⟩ := initialBad hn mem (mem_badRows.mp hj).2
      have ⟨h, hh⟩ : ∃ h, h ∈ holes n := ⟨0, List.mem_range.mpr hn⟩
      have member : (var n j h, true) ∈ c := other ▸
        (show (var n j h, true) ∈ (holes n).map (fun k => (var n j k, true)) from
          List.mem_map.mpr ⟨h, hh, rfl⟩)
      rw [shape] at member
      obtain ⟨k, hk, eq⟩ := List.mem_map.mp member
      have rows := (SatResolutionPigeonhole.var_injective_on_holes
        (List.mem_range.mp hk) (List.mem_range.mp hh) (congrArg Prod.fst eq)).1
      simp [rows.symm]
    have unique : (badRows n (expand n c)).Nodup := List.filter_sublist.nodup List.nodup_range
    exact unique.length_le_of_subset covered
  · have nil : badRows n (expand n c) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun i h => any ⟨i, h⟩
    simp [nil]

private noncomputable def badCount (n : Nat) (c : Clause) : Nat := (badRows n (expand n c)).length

theorem badCountResolution {n : Nat} (hn : 0 < n) (v : Nat) (p q : Clause) :
    badCount n (resolvent v p q) ≤ badCount n p + badCount n q := by
  have supported : badRows n (expand n (resolvent v p q)) ⊆
      badRows n (expand n p) ++ badRows n (expand n q) := by
    intro i hi
    obtain ⟨inRange, bad⟩ := mem_badRows.mp hi
    rcases badResolution hn v p q bad with h | h
    · exact List.mem_append.mpr (.inl (mem_badRows.mpr ⟨inRange, h⟩))
    · exact List.mem_append.mpr (.inr (mem_badRows.mpr ⟨inRange, h⟩))
  have unique : (badRows n (expand n (resolvent v p q))).Nodup :=
    List.filter_sublist.nodup List.nodup_range
  simpa only [badCount, List.length_append] using unique.length_le_of_subset supported

private theorem emptyBadCount (n : Nat) : badCount n [] = n + 1 := by
  classical
  have all : (badRows n (expand n [])).length = (pigeons n).length := by
    unfold badRows
    rw [List.filter_eq_self.mpr]
    intro i hi
    exact decide_eq_true (emptyBad (by simpa [pigeons, Nat.lt_succ_iff] using hi))
  simpa [badCount, pigeons] using all

/-- The first clause whose bad-row count crosses k is a bottleneck with
    at most 2*k bad rows. This uses the chronological DAG, with sharing. -/
theorem bottleneck {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k)
    {lines : CNF} (proof : PureTrace (formula n) lines)
    (crosses : ∃ c ∈ lines ++ formula n, k < badCount n c) :
    ∃ c ∈ lines, k < badCount n c ∧ badCount n c ≤ 2 * k := by
  classical
  induction proof with
  | nil =>
      obtain ⟨c, hc, beyond⟩ := crosses
      have upper := initialBadCount hn hc
      unfold badCount at beyond
      omega
  | @resolve prior p q v _ hp hq _ _ ih =>
      by_cases earlier : ∃ c ∈ prior ++ formula n, k < badCount n c
      · obtain ⟨c, hc, lower, upper⟩ := ih earlier
        exact ⟨c, List.mem_cons_of_mem _ hc, lower, upper⟩
      · obtain ⟨c, hc, lower⟩ := crosses
        rcases List.mem_cons.mp hc with rfl | memPrior
        · have pSmall : badCount n p ≤ k := by
            apply Nat.le_of_not_gt
            exact fun big => earlier ⟨p, hp, big⟩
          have qSmall : badCount n q ≤ k := by
            apply Nat.le_of_not_gt
            exact fun big => earlier ⟨q, hq, big⟩
          have upper := badCountResolution hn v p q
          exact ⟨_, List.mem_cons_self, lower, by omega⟩
        · exact False.elim (earlier ⟨c, memPrior, lower⟩)

/-- Width bottleneck for arbitrary DAG resolution of unary PHP.
    The width being measured is after monotone expansion. -/
theorem pigeonholeWideLine {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k) (small : k < n + 1)
    {lines : CNF} (proof : PureTrace (formula n) lines)
    (empty : [] ∈ lines ++ formula n) :
    ∃ c ∈ lines, (k + 1) * (n + 1 - 2 * k) ≤ (expand n c).eraseDups.length := by
  have crosses : ∃ c ∈ lines ++ formula n, k < badCount n c :=
    ⟨[], empty, by rwa [emptyBadCount]⟩
  obtain ⟨c, hc, lower, upper⟩ := bottleneck hn hk proof crosses
  have width := widthFromBadRows n (expand n c)
  have gain : (k + 1) * (n + 1 - 2 * k) ≤ badCount n c * (n + 1 - badCount n c) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact ⟨c, hc, Nat.le_trans gain width⟩

def incidence (e : Edge) (clauses : List PositiveClause) : Nat :=
  (clauses.filter fun c => decide (e ∈ c)).length

def supportedWidth (grid : List Edge) (c : PositiveClause) : Nat :=
  (grid.filter fun e => decide (e ∈ c)).length

private theorem sumMapAdd {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumIndicators (grid : List Edge) (c : PositiveClause) :
    (grid.map fun e => if decide (e ∈ c) then 1 else 0).sum = supportedWidth grid c := by
  induction grid with
  | nil => rfl
  | cons edge rest ih =>
      by_cases h : edge ∈ c <;> simp [supportedWidth, h] at ih ⊢ <;> omega

private theorem doubleCount (grid : List Edge) (clauses : List PositiveClause) :
    (grid.map fun e => incidence e clauses).sum =
      (clauses.map (supportedWidth grid)).sum := by
  induction clauses with
  | nil =>
      simp only [incidence, List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
      induction grid with
      | nil => rfl
      | cons x xs ih => simpa using ih
  | cons c tail ih =>
      have pointwise (e : Edge) :
          incidence e (c :: tail) = (if decide (e ∈ c) then 1 else 0) + incidence e tail := by
        by_cases h : e ∈ c <;> simp [incidence, h, Nat.add_comm]
      simp only [pointwise, sumMapAdd, sumIndicators, ih, List.map_cons, List.sum_cons]

private theorem sumLower {α : Type} (xs : List α) (f : α → Nat) (lower : Nat)
    (h : ∀ x ∈ xs, lower ≤ f x) : xs.length * lower ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have head := h x List.mem_cons_self
      have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
      omega

private theorem sumUpper {α : Type} (xs : List α) (f : α → Nat) (upper : Nat)
    (h : ∀ x ∈ xs, f x ≤ upper) : (xs.map f).sum ≤ xs.length * upper := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have head := h x List.mem_cons_self
      have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
      omega

/-- One averaging step: if every tracked clause contains at least w edges
    from a nonempty grid, some edge satisfies at least
    ceil(w * clause count / grid size) of them. -/
theorem greedyEdge (grid : List Edge) (clauses : List PositiveClause) (w : Nat)
    (nonempty : grid ≠ [])
    (wide : ∀ c ∈ clauses, w ≤ supportedWidth grid c) :
    ∃ e ∈ grid, w * clauses.length ≤ grid.length * incidence e clauses := by
  classical
  have lower := sumLower clauses (supportedWidth grid) w wide
  have total := doubleCount grid clauses
  let desired := (w * clauses.length + grid.length - 1) / grid.length
  have positive : 0 < grid.length := by cases grid <;> simp_all
  have quotientRuns : w * clauses.length ≤ grid.length * desired := by
    have rem := Nat.mod_lt (w * clauses.length + grid.length - 1) positive
    have div := Nat.div_add_mod (w * clauses.length + grid.length - 1) grid.length
    dsimp [desired]
    omega
  by_cases none : ∀ e ∈ grid, incidence e clauses < desired
  · have existsEdge : ∃ e, e ∈ grid := by
      cases grid with
      | nil => exact False.elim (nonempty rfl)
      | cons x xs => exact ⟨x, List.mem_cons_self⟩
    obtain ⟨e, he⟩ := existsEdge
    have posDesired : 0 < desired := by have lt := none e he; omega
    have cap := sumUpper grid (fun e => incidence e clauses) (desired - 1)
      (fun e he => by have lt := none e he; omega)
    have strict : grid.length * (desired - 1) < w * clauses.length := by
      have product : grid.length * desired =
          grid.length * (desired - 1) + grid.length := by
        calc
          grid.length * desired = grid.length * (desired - 1 + 1) :=
            congrArg (grid.length * ·) (by omega)
          _ = _ := by rw [Nat.mul_add, Nat.mul_one]
      have div := Nat.div_add_mod (w * clauses.length + grid.length - 1) grid.length
      change grid.length * desired + _ = _ at div
      omega
    rw [total] at cap
    rw [Nat.mul_comm clauses.length w] at lower
    omega
  · simp only [Classical.not_forall] at none
    obtain ⟨e, he, bound⟩ := none
    exact ⟨e, he, Nat.le_trans quotientRuns (Nat.mul_le_mul_left _ (Nat.le_of_not_gt bound))⟩

/-- Fix a pigeon in a hole. A clause containing that edge is satisfied;
    the other edges touching the fixed row or column can be deleted. -/
def restrictEdges (row column : Nat) (c : PositiveClause) : Option PositiveClause :=
  if (row, column) ∈ c then none
  else some (c.filter fun e => decide (e.1 ≠ row ∧ e.2 ≠ column))

def RestrictedHits (n : Nat) (place : Nat → Nat) : Option PositiveClause → Prop
  | none => True
  | some c => Hits n place c

theorem restrictEdges_correct {n omitted row column : Nat} {place : Nat → Nat}
    (critical : Critical n omitted place) (rBound : row ≤ n) (hBound : column < n)
    (fixed : place row = column) {c : PositiveClause}
    (wellFormed : ∀ e ∈ c, e.1 ≤ n) :
    RestrictedHits n place (restrictEdges row column c) ↔ Hits n place c := by
  by_cases present : (row, column) ∈ c
  · simp only [restrictEdges, if_pos present, RestrictedHits, true_iff]
    exact ⟨(row, column), present, hBound, fixed⟩
  · simp only [restrictEdges, if_neg present, RestrictedHits]
    constructor
    · intro ⟨e, mem, h, matched⟩
      exact ⟨e, (List.mem_filter.mp mem).1, h, matched⟩
    · intro ⟨⟨p, h⟩, mem, inside, matched⟩
      have rowNe : p ≠ row := by
        intro eq
        subst p
        have same : h = column := matched.symm.trans fixed
        exact present (by simpa [same] using mem)
      have colNe : h ≠ column := by
        intro eq
        subst h
        have pNotOmitted : p ≠ omitted := by
          intro eq
          subst p
          rw [critical.omittedAt] at matched
          omega
        have rowNotOmitted : row ≠ omitted := by
          intro eq
          subst row
          rw [critical.omittedAt] at fixed
          omega
        exact rowNe (critical.injective p (wellFormed _ mem) row rBound
          pNotOmitted rowNotOmitted (matched.trans fixed.symm))
      exact ⟨(p, h), List.mem_filter.mpr ⟨mem, decide_eq_true ⟨rowNe, colNe⟩⟩, inside, matched⟩

/-- A single greedy restriction eliminates the counted clauses completely.
    Surviving clauses may shrink further as the fixed row and column vanish. -/
theorem greedyRestriction (grid : List Edge) (clauses : List PositiveClause) (w : Nat)
    (nonempty : grid ≠ []) (wide : ∀ c ∈ clauses, w ≤ supportedWidth grid c) :
    ∃ e ∈ grid, w * clauses.length ≤ grid.length *
      (clauses.length - (clauses.filterMap (restrictEdges e.1 e.2)).length) := by
  obtain ⟨⟨row, column⟩, member, bound⟩ := greedyEdge grid clauses w nonempty wide
  have partition (cs : List PositiveClause) : (cs.filterMap (restrictEdges row column)).length +
      incidence (row, column) cs = cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
        by_cases present : (row, column) ∈ c <;>
          simp [restrictEdges, incidence, present] at ih ⊢ <;> omega
  have eq : clauses.length - (clauses.filterMap (restrictEdges row column)).length =
      incidence (row, column) clauses := by have count := partition clauses; omega
  exact ⟨(row, column), member, by simpa [eq] using bound⟩

#print axioms widthFromBadRows
#print axioms expand_correct
#print axioms initialBadCount
#print axioms pigeonholeWideLine
#print axioms greedyEdge
#print axioms restrictEdges_correct
#print axioms greedyRestriction

end SatResolutionCritical
