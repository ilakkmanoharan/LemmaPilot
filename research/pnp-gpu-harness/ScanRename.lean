import ScanCache

namespace ScanRename
open SatNeuralCache

def swapEnds {n : Nat} (flip : Fin n → Bool) : Var n → Var n
  | .left i => if flip i then .right i else .left i
  | .right i => if flip i then .left i else .right i
  | .selector i => .selector i
  | .shared i => .shared i
  | .conflictA => .conflictA
  | .conflictB => .conflictB

theorem swapInvolutive {n : Nat} (flip : Fin n → Bool) (v : Var n) :
    swapEnds flip (swapEnds flip v) = v := by
  cases v with
  | left i => cases h : flip i <;> simp [swapEnds, h]
  | right i => cases h : flip i <;> simp [swapEnds, h]
  | selector _ | shared _ | conflictA | conflictB => rfl

def rename {α β : Type} (f : α → β) (c : List (α × Bool)) : List (β × Bool) :=
  c.map fun l => (f l.1, l.2)

/-- All depth-n residuals of the untagged connected family fall in one
renaming class, even if the key retains clause and literal order. -/
theorem allCompleteRename {n : Nat} (a b : Fin n → Bool) :
    ∃ f : Var n → Var n, (∀ v, f (f v) = v) ∧
      (ScanCache.connectedResidual (complete a)).map (rename f) =
        ScanCache.connectedResidual (complete b) := by
  let flip := fun i => a i != b i
  refine ⟨swapEnds flip, swapInvolutive flip, ?_⟩
  have markers (i : Fin n) :
      rename (swapEnds flip) (marker i (a i)) = marker i (b i) := by
    cases ha : a i <;> cases hb : b i <;> simp [marker, rename, pos, swapEnds, flip, ha, hb]
  have bridges (i : Fin n) : rename (swapEnds flip) (ScanCache.bridge i) =
      ScanCache.bridge i := by rfl
  have center : (core n).map (rename (swapEnds flip)) = core n := by rfl
  simp [ScanCache.connectedResidual, residual, complete, block, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, markers, bridges, center]

end ScanRename

#print axioms ScanRename.allCompleteRename
