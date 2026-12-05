import FormalConjecturesForMathlib.Computability.Complexity
import Comp
import PSubsetUpstream

namespace LemmaPilot.CookLevin
open ComplexityTheory BitstringEncoding

def Reduces (L D : DecisionProblem) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧ ∀ x, L x = D (r x)

def NPHard (D : DecisionProblem) : Prop := ∀ L ∈ NP, Reduces L D

private theorem polytimeComp {α β γ : Type} [BitstringEncoding α]
    [BitstringEncoding β] [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨mf⟩ := hf
  obtain ⟨mg⟩ := hg
  exact PvsNP.tm2ComputableInPolyTime_comp mf mg

theorem reducesTrans {L D E : DecisionProblem}
    (hLD : Reduces L D) (hDE : Reduces D E) : Reduces L E := by
  obtain ⟨r, hr, heq⟩ := hLD
  obtain ⟨s, hs, hde⟩ := hDE
  exact ⟨s ∘ r, polytimeComp hr hs, fun x => (heq x).trans (hde (r x))⟩

theorem polytimeOfReduction {L D : DecisionProblem}
    (h : Reduces L D) (hP : D ∈ P) : L ∈ P := by
  obtain ⟨r, hr, heq⟩ := h
  have eq : L = D ∘ r := funext heq
  rw [eq]
  exact polytimeComp hr hP

/-- Recode Tan's tagged pair alphabet into the pinned verifier's bit format. -/
def pairSymbol : Bool ⊕ Option Bool → List Bool
  | .inl b => [true, b]
  | .inr none => [false]
  | .inr (some b) => [true, b, false]

def taggedPair (x w : List Bool) : List (Bool ⊕ Option Bool) :=
  (bitEncode x).map Sum.inl ++ [Sum.inr none] ++ w.map (fun b => Sum.inr (some b))

private theorem encodeBoolCons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

theorem verifierInputRecode (x w : List Bool) :
    (taggedPair x w).flatMap pairSymbol = bitEncode (x, w) := by
  have left (a : List Bool) :
      (a.map Sum.inl).flatMap pairSymbol ++ [false] = delimit a := by
    induction a with
    | nil => rfl
    | cons b bs ih =>
      change true :: b :: ((bs.map Sum.inl).flatMap pairSymbol ++ [false]) = _
      rw [ih]
      rfl
  have right (a : List Bool) :
      (a.map (fun b => Sum.inr (some b))).flatMap pairSymbol = bitEncode a := by
    induction a with
    | nil => rfl
    | cons b bs ih =>
      rw [encodeBoolCons]
      change true :: b :: false :: ((bs.map (fun b => Sum.inr (some b))).flatMap pairSymbol) = _
      rw [ih]
  change (taggedPair x w).flatMap pairSymbol = delimit (bitEncode x) ++ bitEncode w
  simp only [taggedPair, List.flatMap_append]
  exact congrArg₂ List.append (left (bitEncode x)) (right w)

theorem verifierInputLength (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
  have len (a : List Bool) : (bitEncode a).length = 3 * a.length := by
    induction a with
    | nil => rfl
    | cons b bs ih => simp [encodeBoolCons, ih]; omega
  change (delimit (bitEncode x) ++ bitEncode w).length = _
  simp [len]
  omega

abbrev CNF := List (List (Nat × Bool))

def Satisfiable (formula : CNF) : Prop :=
  ∃ assignment : Nat → Bool, ∀ clause ∈ formula,
    ∃ literal ∈ clause, assignment literal.1 = literal.2

open Classical in
noncomputable def satLanguage (admissible : CNF → Prop) (bits : List Bool) : Bool :=
  decide (∃ formula : CNF, bitDecode bits = some formula ∧ bitEncode formula = bits ∧
    admissible formula ∧ Satisfiable formula)

noncomputable def CNFSAT : DecisionProblem := satLanguage (fun _ => True)

noncomputable def ThreeSAT : DecisionProblem :=
  satLanguage (fun formula => ∀ clause ∈ formula, clause.length ≤ 3)

theorem satLanguage_encoded (admissible : CNF → Prop) (formula : CNF) :
    satLanguage admissible (bitEncode formula) = true ↔
      admissible formula ∧ Satisfiable formula := by
  simp only [satLanguage, decide_eq_true_eq, bitDecode_bitEncode, Option.some.injEq]
  constructor
  · rintro ⟨other, rfl, _, h⟩
    exact h
  · intro h
    exact ⟨formula, rfl, rfl, h⟩

/-- The remaining premise is NP-hardness for this concrete encoding. -/
theorem equalityFromThreeSAT (hard : NPHard ThreeSAT) (decider : ThreeSAT ∈ P) :
    P = NP :=
  Set.Subset.antisymm ComplexityTheory.P_subset_NP'
    (fun _ h => polytimeOfReduction (hard _ h) decider)

/-- The same proposition as the negation of the pinned Left to Solve target. -/
theorem negTargetFromCNF (cook : NPHard CNFSAT) (split : Reduces CNFSAT ThreeSAT)
    (decider : ThreeSAT ∈ P) : ¬ (P ≠ NP) :=
  fun hne => hne (equalityFromThreeSAT (fun L h => reducesTrans (cook L h) split) decider)

end LemmaPilot.CookLevin

#print axioms ComplexityTheory.P_subset_NP'
#print axioms LemmaPilot.CookLevin.satLanguage_encoded
#print axioms LemmaPilot.CookLevin.equalityFromThreeSAT
#print axioms LemmaPilot.CookLevin.negTargetFromCNF
#print axioms LemmaPilot.CookLevin.verifierInputRecode
#print axioms LemmaPilot.CookLevin.verifierInputLength
