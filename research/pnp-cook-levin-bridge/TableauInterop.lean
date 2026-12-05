import ExactBridge
import Pkg

namespace LemmaPilot.CookLevin
open ComplexityTheory BitstringEncoding Millennium Turing

/-- Use the pinned canonical input encoding at the tableau machine interface. -/
def canonicalInput : LegacyFinEncoding (List Bool) where
  Γ := Bool
  encode := bitEncode
  decode := bitDecode
  decode_encode := bitDecode_bitEncode
  ΓFin := inferInstance

theorem tableauVerifierInputRecode (x w : List Bool) :
    ((pair_encoding canonicalInput (fin_encoding_string Bool)).encode (x, w)).flatMap
      pairSymbol = bitEncode (x, w) := by
  rw [pair_encoding.encode_eq, ← verifierInputRecode]
  simp only [canonicalInput, fin_encoding_string, taggedPair, List.append_assoc, List.singleton_append, id_eq]; rfl

/-- Transport NP verifiers while preserving each language and the canonical input encoding. -/
def VerifierTransport : Prop :=
  ∀ L ∈ NP, InNondeterministicPolynomialTime canonicalInput (fun x => L x = true)

/-- Convert Tan's dense tableau output to the pinned width-three encoding. -/
def DenseToThree : Prop :=
  ∃ convert : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id bitEncode convert) ∧
    ∀ bits, PvsNP.SAT bits ↔ ThreeSAT (convert bits) = true

theorem threeSATHardFromTableau (transport : VerifierTransport) (output : DenseToThree) :
    NPHard ThreeSAT := by
  intro L hL
  obtain ⟨generate, machine, semantics⟩ := PvsNP.cook_levin.2 canonicalInput
    (fun x => L x = true) (transport L hL)
  obtain ⟨convert, ⟨converter⟩, outputCorrect⟩ := output
  refine ⟨convert ∘ generate, PvsNP.tm2ComputableInPolyTime_comp machine converter, ?_⟩
  intro x
  exact Bool.eq_iff_iff.mpr ((semantics x).trans (outputCorrect (generate x)))

theorem equalityFromTableau (transport : VerifierTransport) (output : DenseToThree)
    (decider : ThreeSAT ∈ P) : P = NP :=
  equalityFromThreeSAT (threeSATHardFromTableau transport output) decider

end LemmaPilot.CookLevin

#print axioms LemmaPilot.CookLevin.tableauVerifierInputRecode
#print axioms LemmaPilot.CookLevin.threeSATHardFromTableau
#print axioms LemmaPilot.CookLevin.equalityFromTableau
