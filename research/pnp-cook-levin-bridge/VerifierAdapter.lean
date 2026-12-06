import TableauInterop

namespace LemmaPilot.CookLevin
open ComplexityTheory BitstringEncoding Turing
open ComplexityTheory.PSubsetNP (ReachesIn)

namespace TaggedRecoder

abbrev Symbol := Bool ⊕ Option Bool
abbrev Stack := Option Bool

abbrev input : Stack := none
abbrev scratch : Stack := some false
abbrev output : Stack := some true

abbrev Alphabet : Stack → Type
  | none => Symbol
  | some _ => Bool

-- Read a source symbol or transfer a bit from the scratch stack.
abbrev Control := Option Symbol × Option Bool
abbrev Stmt := TM2.Stmt Alphabet Bool Control

def readNext : Stmt := .goto (fun _ => false)

def program : Bool → Stmt
  | false => .pop input (fun s a => (a, s.2))
      (.branch (fun s => s.1.isNone) (.goto fun _ => true)
        (.branch (fun s => match s.1 with | some (.inl _) => true | _ => false)
          (.push scratch (fun _ => true)
            (.push scratch (fun s => match s.1 with | some (.inl b) => b | _ => false) readNext))
          (.branch (fun s => match s.1 with | some (.inr (some _)) => true | _ => false)
            (.push scratch (fun _ => true)
              (.push scratch (fun s => match s.1 with | some (.inr (some b)) => b | _ => false)
                (.push scratch (fun _ => false) readNext)))
            (.push scratch (fun _ => false) readNext))))
  | true => .pop scratch (fun s b => (s.1, b))
      (.branch (fun s => s.2.isNone) .halt
        (.push output (fun s => s.2.getD false) (.goto fun _ => true)))

abbrev machine : FinTM2 where
  K := Stack
  k₀ := input
  k₁ := output
  Γ := Alphabet
  Λ := Bool
  main := false
  σ := Control
  initialState := (none, none)
  m := program

def contents (src : List Symbol) (rev out : List Bool) : ∀ k, List (Alphabet k)
  | none => src
  | some false => rev
  | some true => out

def config (label : Option Bool) (state : Control) (src : List Symbol)
    (rev out : List Bool) : machine.Cfg :=
  ⟨label, state, contents src rev out⟩

@[simp] theorem updateInput (src src' : List Symbol) (rev out : List Bool) :
    Function.update (contents src rev out) input src' = contents src' rev out := by
  funext k
  rcases k with _ | (_ | _) <;> simp [contents, Function.update]

@[simp] theorem updateScratch (src : List Symbol) (rev rev' out : List Bool) :
    Function.update (contents src rev out) scratch rev' = contents src rev' out := by
  funext k
  rcases k with _ | (_ | _) <;> simp [contents, Function.update]

@[simp] theorem updateOutput (src : List Symbol) (rev out out' : List Bool) :
    Function.update (contents src rev out) output out' = contents src rev out' := by
  funext k
  rcases k with _ | (_ | _) <;> simp [contents, Function.update]

theorem readSymbol (s : Control) (a : Symbol) (src : List Symbol) (rev out : List Bool) :
    machine.step (config (some false) s (a :: src) rev out) =
      some (config (some false) (some a, s.2) src ((pairSymbol a).reverse ++ rev) out) := by
  rcases a with b | (_ | b) <;>
    simp [machine, FinTM2.step, TM2.step, config, program, TM2.stepAux,
      contents, pairSymbol, readNext, input, scratch, Function.update] <;> rfl

theorem readEnd (s : Control) (rev out : List Bool) :
    machine.step (config (some false) s [] rev out) =
      some (config (some true) (none, s.2) [] rev out) := by
  simp [machine, FinTM2.step, TM2.step, config, program, TM2.stepAux, contents]; rfl

theorem writeBit (s : Control) (b : Bool) (src : List Symbol) (rev out : List Bool) :
    machine.step (config (some true) s src (b :: rev) out) =
      some (config (some true) (s.1, some b) src rev (b :: out)) := by
  simp [machine, FinTM2.step, TM2.step, config, program, TM2.stepAux, contents]; rfl

theorem writeEnd (s : Option Bool) (out : List Bool) :
    machine.step (config (some true) (none, s) [] [] out) = some (haltList machine out) := by
  simp [machine, FinTM2.step, TM2.step, config, program, TM2.stepAux, contents, haltList]
  congr 2
  funext k
  rcases k with _ | (_ | _) <;> rfl

theorem readAll (s : Control) (src : List Symbol) (rev : List Bool) :
    ReachesIn machine.step (config (some false) s src rev [])
      (config (some true) (none, s.2) [] ((src.flatMap pairSymbol).reverse ++ rev) [])
      (src.length + 1) := by
  induction src generalizing s rev with
  | nil => exact ReachesIn.single (readEnd s rev [])
  | cons a src ih =>
    have h := (ReachesIn.single (readSymbol s a src rev [])).trans
      (ih (some a, s.2) ((pairSymbol a).reverse ++ rev))
    simpa [List.flatMap_cons, List.reverse_append, List.append_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using h

theorem writeAll (s : Option Bool) (rev out : List Bool) :
    ReachesIn machine.step (config (some true) (none, s) [] rev out)
      (haltList machine (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing s out with
  | nil => exact ReachesIn.single (writeEnd s out)
  | cons b rev ih =>
    have h := (ReachesIn.single (writeBit (none, s) b [] rev out)).trans (ih (some b) (b :: out))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using h

theorem outputLength (src : List Symbol) : (src.flatMap pairSymbol).length ≤ 3 * src.length := by
  induction src with
  | nil => simp
  | cons a src ih =>
    have h : (pairSymbol a).length ≤ 3 := by rcases a with _ | (_ | _) <;> simp [pairSymbol]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem initial (src : List Symbol) :
    initList machine src = config (some false) (none, none) src [] [] := by
  simp only [initList, config]
  congr 1
  funext k
  rcases k with _ | (_ | _) <;> rfl

/-- Each input symbol takes one transition, each output bit takes one transition,
and switching phases and halting each take one transition. -/
noncomputable def recoder : TM2ComputableInPolyTime
    (id : List Symbol → List Symbol) (id : List Bool → List Bool)
    (List.flatMap pairSymbol) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 4 * Polynomial.X + 2
  outputsFun src := by
    apply ReachesIn.toEvalsToInTime
    change ReachesIn machine.step (initList machine (src.map id))
      (haltList machine ((src.flatMap pairSymbol).map id)) _
    simp only [List.map_id, initial]
    have h := (readAll (none, none) src []).trans
      (writeAll none ((src.flatMap pairSymbol).reverse ++ []) [])
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h
    refine h.mono ?_
    have hlen := outputLength src
    simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega

end TaggedRecoder
/-- Recoding computes the identity on pairs across the two input encodings. -/
noncomputable def verifierRecoder : TM2ComputableInPolyTime
    (Millennium.pair_encoding canonicalInput (Millennium.fin_encoding_string Bool)).encode
    (bitEncode (α := List Bool × List Bool)) id where
  toTM2ComputableAux := TaggedRecoder.recoder.toTM2ComputableAux
  time := TaggedRecoder.recoder.time
  outputsFun pair := by
    rcases pair with ⟨x, w⟩
    simp only [id_eq]
    rw [← tableauVerifierInputRecode x w]
    exact TaggedRecoder.recoder.outputsFun
      ((Millennium.pair_encoding canonicalInput (Millennium.fin_encoding_string Bool)).encode (x, w))

theorem transportCheckingRelation {R : (List Bool × List Bool) → Bool}
    (h : IsPolyTime R) :
    Millennium.PolynomialTimeCheckingRelation canonicalInput (Millennium.fin_encoding_string Bool)
      (fun x w => R (x, w) = true) := by
  obtain ⟨check⟩ := h
  obtain ⟨machine⟩ := PvsNP.tm2ComputableInPolyTime_comp verifierRecoder check
  exact ⟨R, machine, fun _ => Iff.rfl⟩

/-- An exponent dominates the original witness polynomial on every nonempty input.
The factor three comes from the actual canonical input encoding. -/
theorem polynomialFitsPower (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, 0 < n → p.eval n ≤ (3 * n) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, fun n hn => ?_⟩
    have base : 1 ≤ 3 * n := by omega
    have hpa := (ha n hn).trans (Nat.pow_le_pow_right base (le_max_left a b))
    have hqb := (hb n hn).trans (Nat.pow_le_pow_right base (le_max_right a b))
    rw [Polynomial.eval_add, pow_succ]
    calc
      p.eval n + q.eval n ≤ (3 * n) ^ max a b + (3 * n) ^ max a b := Nat.add_le_add hpa hqb
      _ = (3 * n) ^ max a b * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  | monomial d c =>
    refine ⟨c + d, fun n hn => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have h₂ : 2 ≤ 3 * n := by omega
    exact Nat.mul_le_mul ((Nat.le_of_lt (Nat.lt_two_pow_self (n := c))).trans
      (Nat.pow_le_pow_left h₂ c)) (Nat.pow_le_pow_left (by omega) d)

/-- The empty input has a fixed answer. For all other inputs the original
witness bound is checked before accepting the verifier's result. -/
def boundedVerifier (L : DecisionProblem) (p : Polynomial ℕ)
    (R : (List Bool × List Bool) → Bool) (pair : List Bool × List Bool) : Bool :=
  match pair.1 with
  | [] => pair.2.isEmpty && L []
  | _ :: _ => decide (pair.2.length ≤ p.eval pair.1.length) && R pair

private theorem canonicalInputLength (x : List Bool) :
    (canonicalInput.encode x).length = 3 * x.length := by
  have h := verifierInputLength x []
  change (delimit (bitEncode x) ++ ([] : List Bool)).length = _ at h
  simp only [List.append_nil, length_delimit, List.length_nil, Nat.mul_zero, Nat.add_zero] at h
  change (bitEncode x).length = _
  omega

theorem boundedVerifierLanguage {L : DecisionProblem} {p : Polynomial ℕ}
    {R : (List Bool × List Bool) → Bool}
    (spec : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) :
    ∃ k : ℕ, ∀ x, L x = true ↔ ∃ w : List Bool,
      w.length ≤ (canonicalInput.encode x).length ^ k ∧ boundedVerifier L p R (x, w) = true := by
  obtain ⟨k, hk⟩ := polynomialFitsPower p
  refine ⟨k, fun x => ?_⟩
  cases x with
  | nil =>
    constructor
    · intro h
      exact ⟨[], Nat.zero_le _, by simp [boundedVerifier, h]⟩
    · rintro ⟨w, _, h⟩
      exact (Bool.and_eq_true_iff.mp h).2
  | cons b bs =>
    simp only [boundedVerifier, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨w, hlen, hR⟩ := (spec (b :: bs)).mp h
      have hcap := hk (b :: bs).length (by simp)
      rw [canonicalInputLength]
      exact ⟨w, hlen.trans hcap, hlen, hR⟩
    · rintro ⟨w, _, hlen, hR⟩
      exact (spec _).mpr ⟨w, hlen, hR⟩

/-- The remaining obligation is a pinned machine for the guarded Boolean verifier. -/
theorem verifierTransportOfBoundedComputable
    (guard : ∀ (L : DecisionProblem) (p : Polynomial ℕ)
      (R : (List Bool × List Bool) → Bool), IsPolyTime R → IsPolyTime (boundedVerifier L p R)) :
    VerifierTransport := by
  intro L hL
  obtain ⟨p, R, hR, spec⟩ := hL
  obtain ⟨k, hk⟩ := boundedVerifierLanguage spec
  exact ⟨Bool, inferInstance, fun x w => boundedVerifier L p R (x, w) = true, k,
    transportCheckingRelation (guard L p R hR), hk⟩

end LemmaPilot.CookLevin

#print axioms LemmaPilot.CookLevin.TaggedRecoder.recoder
#print axioms LemmaPilot.CookLevin.verifierRecoder
#print axioms LemmaPilot.CookLevin.transportCheckingRelation
#print axioms LemmaPilot.CookLevin.boundedVerifierLanguage
#print axioms LemmaPilot.CookLevin.verifierTransportOfBoundedComputable
