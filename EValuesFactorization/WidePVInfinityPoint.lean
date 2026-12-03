import EValuesFactorization.WidePVGroup
import EValuesFactorization.RamifiedInfinityPVRealization
import EValuesFactorization.InfinityLaurentFramePower

/-! Realize the actual wide PV candidate in the formal infinity phase algebra. -/

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Polynomial WideE

namespace EValuesFactorization

local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q" => LaurentLogBase κ
local notation "L" => RatFunc (LaurentSeries κ)
local notation "Log" => (LaurentSeries κ)[X]

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option synthInstance.maxHeartbeats 120000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra (IntermediateField.toSubfield (algebraicClosure ℚ ℂ)))}
  (W : RamifiedFundamental F Y) {α E : Type*} [LinearOrder α]

local instance wideInfinityCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance wideInfinityCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra
local instance wideInfinityCandidateScalars : SMul κ W.candidate :=
  (wideInfinityCandidateGround W).toSMul
local instance wideInfinityCandidateTower : IsScalarTower κ Q W.candidate := by
  apply IsScalarTower.of_algebraMap_eq (R := κ) (S := Q) (A := W.candidate)
  intro a
  apply Subtype.ext
  change algebraMap κ L a = algebraMap Q L (algebraMap κ Q a)
  exact IsScalarTower.algebraMap_apply κ Q L a

local notation "P" => LaurentLattice α Log
local notation "U" => stage17_formalFundamental κ W.degree W.positive F.amplitudes W.factor

local instance wideInfinityPhaseRing : CommRing P := by
  classical
  letI : Field κ := Subfield.toField _
  exact @AddMonoidAlgebra.commRing Log (α →₀ ℤ) inferInstance inferInstance

private theorem actualWidePVCandidate_det_ne_zero : (U).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U).mp W.invertible)

/-- The unit matrix generating the original differential algebra, with its
stored ramification and original origin normalization. -/
def widePVCandidateFundamental : (Matrix ι ι W.candidate)ˣ :=
  candidateMatrixUnit (B := Q) U (actualWidePVCandidate_det_ne_zero W)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The formal infinity frame yields a point of the original ramified wide
PV algebra and matches its stored fundamental matrix up to a constant
invertible matrix. -/
theorem exists_widePVCandidateInfinityPoint [IsDomain P]
    [Field E] [Algebra P E] [IsFractionRing P E] [Algebra κ E] [IsScalarTower κ P E]
    {m : ℕ} (hm : 0 < m) (w : (α →₀ ℤ) →+ κ) (hw : Function.Injective w)
    (V : (Matrix ι ι P)ˣ)
    (hV : matrixDerivative (phaseDerivation (k := κ) (formalInfinityLaurentLogDerivation (W.degree * m)) w)
        (V : Matrix ι ι P) =
      (((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • F.system).map
        (infinityPhaseBaseEvaluation (k := κ) (α := α) (W.degree * m)
          (Nat.mul_pos (Nat.pos_of_ne_zero W.positive) hm))) * (V : Matrix ι ι P)) :
    ∃ (f : W.candidate →ₐ[κ] P) (G : (Matrix ι ι κ)ˣ),
      (∀ a, phaseDerivation (k := κ) (formalInfinityLaurentLogDerivation (W.degree * m)) w (f a) =
        f (algebraMap Q W.candidate (stage17_laurentBasePullback κ W.degree (LaurentPolynomial.T (-1))) *
          widePVCandidateDerivation W a)) ∧
      (∀ b, f (algebraMap Q W.candidate b) = ramifiedInfinityPhaseBase (k := κ) (α := α) m hm b) ∧
      Units.map f.toRingHom.mapMatrix.toMonoidHom (widePVCandidateFundamental W) =
        V * Units.map (algebraMap κ P).mapMatrix.toMonoidHom G := by
  letI : IsAlgClosed κ := stage17_algebraicTaylorField_isAlgClosed
  let δ := manuscriptBaseDerivation (k := κ) W.degree
  let D := formalAmbientDerivation (k := κ) W.degree W.positive
  let A := (stage17_laurentBasePullback κ W.degree).mapMatrix F.system
  let u := widePVCandidateFundamental W
  have hB (a : Q) : D (algebraMap Q L a) = algebraMap Q L (δ a) :=
    formalBaseEmbedding_differential W.degree W.positive a
  have hUG (i j : ι) : D (U i j) = ∑ l, algebraMap Q L (A i l) * U l j := by
    have h := congrFun (congrFun W.equation i) j
    simpa only [matrixDerivative_apply, Matrix.mul_apply, Matrix.map_apply] using h
  have hb₀ : Function.Injective (algebraMap Q W.candidate) := by
    intro a b hab
    exact formalBaseEmbedding_injective (congrArg Subtype.val hab)
  have hU : matrixDerivative (widePVCandidateDerivation W) u.val =
      ((algebraMap Q W.candidate).comp (stage17_laurentBasePullback κ W.degree)).mapMatrix F.system *
        u.val := by
    exact candidateKDerivation_ode δ D U A (actualWidePVCandidate_det_ne_zero W) hB hUG
  have hgen : Algebra.adjoin Q
      (insert (Matrix.det (↑u⁻¹ : Matrix ι ι W.candidate))
        (Set.range (fun ij : ι × ι => u.val ij.1 ij.2))) = ⊤ :=
    candidateMatrixUnit_generates U (actualWidePVCandidate_det_ne_zero W)
  exact exists_ramifiedInfinityPVRealization (E := E) W.degree m (Nat.pos_of_ne_zero W.positive) hm w hw
    (widePVCandidateDerivation W) hb₀ (widePVCandidateDerivation_algebraMap W) F.system V u hV hU hgen

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A further power cover makes the phase frame compatible with the
already marked origin ramification. -/
theorem exists_widePVCandidateInfinityPoint_of_frame [IsDomain P]
    {q : ℕ} (hq : 0 < q) (w : (α →₀ ℤ) →+ κ) (hw : Function.Injective w)
    (V : (Matrix ι ι P)ˣ)
    (hV : matrixDerivative (phaseDerivation (k := κ) (formalInfinityLaurentLogDerivation q) w) V.val =
      (AddMonoidAlgebra.singleZeroRingHom : Log →+* P).mapMatrix
        ((((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • F.system).map
          (infinityLaurentEvaluation q hq)).map Polynomial.C) * V.val) :
    ∃ f : W.candidate →ₐ[κ] P,
      (∀ a, phaseDerivation (k := κ) (formalInfinityLaurentLogDerivation (W.degree * q))
          ((W.degree : κ)⁻¹ • w) (f a) =
        f (algebraMap Q W.candidate (stage17_laurentBasePullback κ W.degree (LaurentPolynomial.T (-1))) *
          widePVCandidateDerivation W a)) ∧
      ∀ b, f (algebraMap Q W.candidate b) = ramifiedInfinityPhaseBase (k := κ) (α := α) q hq b := by
  let hN := Nat.pos_of_ne_zero W.positive
  let V' := Units.map (formalPhasePowerCover W.degree hN).mapMatrix.toMonoidHom V
  let w' := (W.degree : κ)⁻¹ • w
  have hw' : Function.Injective w' := by
    intro a b h
    change (W.degree : κ)⁻¹ * w a = (W.degree : κ)⁻¹ * w b at h
    exact hw (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr W.positive)) h)
  have h := formalInfinityFrame_powerCover (K := κ) (α := α) hq hN w
    ((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • F.system) V.val hV
  have hV' : matrixDerivative
      (phaseDerivation (k := κ) (formalInfinityLaurentLogDerivation (W.degree * q)) w') V'.val =
      (((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • F.system).map
        (infinityPhaseBaseEvaluation (k := κ) (α := α) (W.degree * q) (Nat.mul_pos hN hq))) *
        V'.val := by
    simpa only [Nat.mul_comm q W.degree] using h
  let E := FractionRing P
  let i : P →+* E := algebraMap P E
  let e : κ →+* E := i.comp (algebraMap κ P)
  letI fieldOverScalars : Algebra κ E := e.toAlgebra
  letI : SMul κ E := fieldOverScalars.toSMul
  have he (c : κ) : algebraMap κ E c = i (algebraMap κ P c) := rfl
  letI : IsScalarTower κ P E := IsScalarTower.of_algebraMap_eq (R := κ) (S := P) (A := E) he
  obtain ⟨f, G, hf, hb, _⟩ :=
    exists_widePVCandidateInfinityPoint (E := E) W hq w' hw' V' hV'
  exact ⟨f, hf, hb⟩

end EValuesFactorization
