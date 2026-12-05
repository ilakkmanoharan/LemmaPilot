import SatAdaptiveCache

namespace SatCacheFrontier

/-- The depth-indexed prefix of a binary splitting run. Its existence
asserts that both branches survive to the required frontier. -/
inductive FullPrefix (State : Type) : Nat → Type where
  | leaf (state : State) : FullPrefix State 0
  | split {d : Nat} (left right : FullPrefix State d) : FullPrefix State (d+1)

def FullPrefix.frontier {State : Type} {d : Nat} : FullPrefix State d → List State
  | .leaf s => [s]
  | .split left right => left.frontier ++ right.frontier

theorem FullPrefix.frontier_length {State : Type} {d : Nat} (run : FullPrefix State d) :
    run.frontier.length = 2 ^ d := by
  induction run with
  | leaf => rfl
  | split left right hl hr =>
    simp only [frontier, List.length_append, hl, hr, Nat.pow_succ]
    omega

/-- If a run survives to this depth and every pair of frontier positions
has non-isomorphic connected residuals, each position requires its own
key. The branching choices can vary arbitrarily between nodes. -/
theorem frontierCacheLowerBound {n d : Nat} {State Key : Type}
    (run : FullPrefix State d) (residual : State → SatRenamingCache.Formula n)
    (key : SatRenamingCache.Formula n → Key)
    (sound : SatRenamingCache.SoundCanonicalKey key)
    (separated : run.frontier.Pairwise fun s t =>
      ¬ SatRenamingCache.OccurrenceRenaming (residual s) (residual t))
    (probes : List Key)
    (visited : run.frontier.map (key ∘ residual) ⊆ probes) :
    2 ^ d ≤ probes.length := by
  have distinct : (run.frontier.map (key ∘ residual)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact separated.imp fun h eq => h (sound _ _ eq)
  simpa only [List.length_map, FullPrefix.frontier_length] using
    distinct.length_le_of_subset visited

#print axioms frontierCacheLowerBound

end SatCacheFrontier
