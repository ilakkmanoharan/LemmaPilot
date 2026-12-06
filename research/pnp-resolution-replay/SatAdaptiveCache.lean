import SatRenamingCache

namespace SatAdaptiveCache

open SatRenamingCache
open SatNeuralCache (State)

def splitA {n : Nat} (b : Bool) (c : Clause n) : Option (Clause n) :=
  if c.any (fun l => l == (Vertex.conflictA, b)) then none
  else some (c.filter fun l => l.1 != Vertex.conflictA)

theorem conflictFirstUnits {n : Nat} (s : State n) (b : Bool) :
    [pos Vertex.conflictB] ∈ (residual s).filterMap (splitA b) ∧
    [neg Vertex.conflictB] ∈ (residual s).filterMap (splitA b) := by
  have sub {c : Clause n} (h : c ∈ core n) : c ∈ residual s :=
    List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  cases b <;> constructor <;> apply List.mem_filterMap.mpr
  · exact ⟨[pos .conflictA, pos .conflictB], sub (by simp [core]), rfl⟩
  · exact ⟨[pos .conflictA, neg .conflictB], sub (by simp [core]), rfl⟩
  · exact ⟨[neg .conflictA, pos .conflictB], sub (by simp [core]), rfl⟩
  · exact ⟨[neg .conflictA, neg .conflictB], sub (by simp [core]), rfl⟩

/-- Row existence and pairwise exclusion within each row and column. -/
def FunctionalGrid {rows cols : Nat} (a : Fin rows → Fin cols → Bool) : Prop :=
  (∀ i, ∃ j, a i j = true) ∧
  (∀ i j k, a i j = true → a i k = true → j = k) ∧
  (∀ i k j, a i j = true → a k j = true → i = k)

/-- After choosing a hole, index the chosen row and hole by zero.
The two exclusion constraints force the rest of that row and column to zero.
All constraints on surviving cells are exactly those of the smaller grid. -/
theorem restrictGrid {r c : Nat} (a : Fin (r+1) → Fin (c+1) → Bool)
    (chosen : a 0 0 = true) :
    FunctionalGrid a ↔
      (∀ j : Fin c, a 0 j.succ = false) ∧
      (∀ i : Fin r, a i.succ 0 = false) ∧
      FunctionalGrid (fun (i : Fin r) (j : Fin c) => a i.succ j.succ) := by
  constructor
  · rintro ⟨existsHole, row, col⟩
    have noRow (j : Fin c) : a 0 j.succ = false := by
      cases h : a 0 j.succ
      · rfl
      · have e := congrArg Fin.val (row 0 0 j.succ chosen h)
        simp at e
    have noCol (i : Fin r) : a i.succ 0 = false := by
      cases h : a i.succ 0
      · rfl
      · have e := congrArg Fin.val (col 0 i.succ 0 chosen h)
        simp at e
    refine ⟨noRow, noCol, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨j, hj⟩ := existsHole i.succ
      refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
      simp [noCol]
    · intro i j k hj hk
      exact Fin.succ_inj.mp (row i.succ j.succ k.succ hj hk)
    · intro i k j hi hk
      exact Fin.succ_inj.mp (col i.succ k.succ j.succ hi hk)
  · rintro ⟨noRow, noCol, existsHole, row, col⟩
    refine ⟨?_, ?_, ?_⟩
    · refine Fin.cases ⟨0, chosen⟩ ?_
      intro i
      obtain ⟨j, hj⟩ := existsHole i
      exact ⟨j.succ, hj⟩
    · intro i j k
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact Fin.cases (by simp) (fun k => by simp [noRow]) k
        · simp [noRow]
      · refine Fin.cases (by simp [noCol]) (fun j => ?_) j
        refine Fin.cases (by simp [noCol]) (fun k hj hk => ?_) k
        exact congrArg Fin.succ (row i j k hj hk)
    · intro i k j
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Fin.cases (by simp) (fun k => by simp [noCol]) k
        · simp [noCol]
      · refine Fin.cases (by simp [noRow]) (fun i => ?_) i
        refine Fin.cases (by simp [noRow]) (fun k hi hk => ?_) k
        exact congrArg Fin.succ (col i k j hi hk)

/-- Relabeling holes preserves the three kinds of constraints. -/
theorem relabelHoles {r c : Nat} (a : Fin r → Fin c → Bool)
    (p q : Fin c → Fin c) (pq : ∀ j, p (q j) = j)
    (qp : ∀ j, q (p j) = j) :
    FunctionalGrid (fun i j => a i (p j)) ↔ FunctionalGrid a := by
  constructor
  · rintro ⟨existsHole, row, col⟩
    refine ⟨fun i => ?_, fun i j k hj hk => ?_, fun i k j hi hk => ?_⟩
    · obtain ⟨j, hj⟩ := existsHole i
      exact ⟨p j, hj⟩
    · have e := row i (q j) (q k) (by simpa [pq]) (by simpa [pq])
      simpa [pq] using congrArg p e
    · exact col i k (q j) (by simpa [pq]) (by simpa [pq])
  · rintro ⟨existsHole, row, col⟩
    refine ⟨fun i => ?_, fun i j k hj hk => by simpa [qp] using congrArg q (row i _ _ hj hk), ?_⟩
    · obtain ⟨j, hj⟩ := existsHole i
      exact ⟨q j, by simpa [pq]⟩
    · exact fun i k j hi hk => col i k (p j) hi hk

def swapHole {c : Nat} (h j : Fin (c+1)) : Fin (c+1) :=
  if j = 0 then h else if j = h then 0 else j

theorem swapHole_involutive {c : Nat} (h j : Fin (c+1)) :
    swapHole h (swapHole h j) = j := by
  by_cases hz : h = 0
  · subst h
    by_cases jz : j = 0 <;> simp [swapHole, jz]
  · by_cases jz : j = 0
    · subst j
      simp [swapHole, hz]
    · by_cases jh : j = h
      · subst j
        simp [swapHole, hz]
      · simp [swapHole, jz, jh]

/-- Any choice in the first row leaves exactly the same grid constraints
on the remaining cells, after swapping the chosen column with zero. -/
theorem restrictAnyHole {r c : Nat} (a : Fin (r+1) → Fin (c+1) → Bool)
    (h : Fin (c+1)) (chosen : a 0 h = true) :
    FunctionalGrid a ↔
      (∀ j : Fin c, a 0 (swapHole h j.succ) = false) ∧
      (∀ i : Fin r, a i.succ h = false) ∧
      FunctionalGrid (fun (i : Fin r) (j : Fin c) => a i.succ (swapHole h j.succ)) := by
  have renamed := relabelHoles a (swapHole h) (swapHole h)
    (swapHole_involutive h) (swapHole_involutive h)
  have restricted := restrictGrid (fun i j => a i (swapHole h j))
    (by simpa [swapHole] using chosen)
  have zero : swapHole h 0 = h := by simp [swapHole]
  exact renamed.symm.trans (by simpa only [zero] using restricted)

theorem zeroHoleConflict (a : Fin 1 → Fin 0 → Bool) : ¬ FunctionalGrid a := by
  intro sat
  obtain ⟨j, _⟩ := sat.1 0
  exact Fin.elim0 j

/-- A multiway row split has one branch per hole. If branches of equal
grid size share their cache entry, there is one expanded row per size. -/
def mergedRowBranches : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + mergedRowBranches n

theorem mergedRowBranches_exact (n : Nat) :
    2 * mergedRowBranches n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mergedRowBranches, Nat.mul_add, ih, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

end SatAdaptiveCache

#print axioms SatAdaptiveCache.conflictFirstUnits
#print axioms SatAdaptiveCache.restrictAnyHole
#print axioms SatAdaptiveCache.zeroHoleConflict
#print axioms SatAdaptiveCache.mergedRowBranches_exact
