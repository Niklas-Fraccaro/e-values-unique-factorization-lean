import EValuesFactorization.SelectedFourierInfinityFrame
import EValuesFactorization.SelectedStrictBorelInfinityPhase
import WideEIntegralClosed.RetainedDenominators
import Stage41SameSelectedScalarNormalForm
import Stage41StrictSeriesCorrespondence
import SelectedFourierActualNormalForm

/-! Retain the same selected operator in the origin and infinity frames. -/

noncomputable section

open StrictEUnit WideEIntegralClosed Polynomial
open scoped LaurentSeries Matrix BigOperators NumberField

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "B" => Polynomial (LaurentSeries κ)

/-- An actual infinity frame for the ordinary derivative system whose Euler
matrix is the given finite Laurent matrix. -/
def HasArithmeticInfinityFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentPolynomial κ)) : Prop :=
  ∃ (q : ℕ) (hq : 0 < q) (m : ℕ) (wt : (Fin m →₀ ℤ) →+ κ)
    (Y : (Matrix ι ι (LaurentLattice (Fin m) B))ˣ),
    Function.Injective wt ∧
      matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) wt) Y.val =
        AddMonoidAlgebra.singleZeroRingHom.mapMatrix
          ((((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • A).map
            (infinityLaurentEvaluation q hq)).map Polynomial.C) * Y.val

set_option maxHeartbeats 1300000 in
/-- The zero Euler system has the identity infinity frame. -/
theorem hasArithmeticInfinityFrame_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    HasArithmeticInfinityFrame (0 : Matrix ι ι (LaurentPolynomial κ)) := by
  let w : (Fin 0 →₀ ℤ) →+ κ := 0
  have hw : Function.Injective w := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨1, Nat.one_pos, 0, w, 1, hw, ?_⟩
  simp [matrixDerivative_one]

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The broad arithmetic origin frame and its formal infinity companion
come from the identical selected Borel tuple. -/
theorem exists_wideArithmeticFrame_with_infinity (f : ℂ → ℂ) (hf : WideE.IsWideEFunction f) :
    ∃ (d : ℕ) (frame : BroadArithmeticFrame (Fin d))
      (solutions : Matrix (Fin d) (Fin d) (subfieldEntireFunctionAlgebra k₀)),
      0 < d ∧ Stage17ActualEulerFrameRelation k₀ frame.system 0 solutions ∧
      (∃ i j : Fin d, (solutions i j).val.val = f) ∧ HasArithmeticInfinityFrame frame.system := by
  by_cases hne : f = fun _ => 0
  · subst f
    let F := (stage27_trivialFrame k₀)
    let W : BroadArithmeticFrame (Fin 1) :=
      ⟨F.B, F.M, F.F, fun i j => WideE.isWideEFunction_of_strict (F.strict i j),
        F.rational, F.relation, F.invertible_at_one⟩
    exact ⟨1, W, 0, Nat.one_pos, by intro z i j; simp, ⟨0, 0, rfl⟩,
      hasArithmeticInfinityFrame_zero (Fin 1)⟩
  obtain ⟨a, expansion, ⟨C⟩⟩ := exists_broadBorelCompanion hf hne
  let S := C.source expansion
  let hFinite := S.fourier_equations.2.1
  have hRoots : ∀ ξ : κ, (sameFourierEulerCoefficientSymbols S.reciprocalArray hFinite 0).eval ξ = 0 →
      ∃ q : ℚ, algebraMap ℚ κ q = ξ := by
    intro ξ hξ
    exact subfactorial_binomial_rational ξ (Algebra.IsIntegral.isIntegral ξ)
      (C.fourierRoot_binomialDenominators expansion hFinite ξ hξ)
  obtain ⟨F⟩ := broadScalarFrobeniusBasis_of_retainedFourier_denominators
    S.reciprocalArray hFinite S.fourier_equations.2.2.1 (hasBroadRetainedFourierDenominators C expansion) hRoots
  let hc := S.fourier_leading.1
  let hLead := S.fourier_leading.2
  let hd := S.fourier_equations.1
  let U : Matrix (Fin S.fourierOrder) (Fin S.fourierOrder) (subfieldEntireFunctionAlgebra k₀) :=
    fun i _ => arithmeticRealization ⟨stage28_derivativeJet S.fourierOrder f i, hf.iteratedDeriv i.val⟩
  refine ⟨S.fourierOrder, F.arithmeticFrame hc hLead hd, U, hd, ?_, ?_, ?_⟩
  · intro z i j
    simpa [BroadScalarFrobeniusBasis.arithmeticFrame, U, arithmeticRealization] using
      stage28_derivativeJet_solution k₀ S.fourierOrder S.order (stage61_fourierCorner S.reciprocalArray)
        S.fourierOperator f ⟨hc, hLead, S.actual_equation hf⟩ z i
  · exact ⟨⟨0, hd⟩, ⟨0, hd⟩, stage28_derivativeJet_zero S.fourierOrder hd f⟩
  · letI : IsAlgClosed k₀ := StrictEUnit.algebraicComplex_isAlgClosed
    exact exists_selectedFourierInfinityFrame k₀ S.order S.operator S.leading_ne_zero S.regular
      (broadBorelCompanion_source_phaseData C expansion)

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The strict origin and infinity frames use the literal same selected tuple,
with the strict origin amplitudes preserved. -/
theorem exists_strictArithmeticFrame_with_infinity (f : ℂ → ℂ) (hf : IsStrictEFunction f) :
    ∃ (d : ℕ) (frame : Stage27ArithmeticFrame k₀ (Fin d)),
      0 < d ∧ Nonempty (Stage27CoveredFunction k₀ frame f) ∧ HasArithmeticInfinityFrame frame.B := by
  by_cases hne : f = fun _ => 0
  · subst f
    exact ⟨1, stage27_trivialFrame _, Nat.one_pos, ⟨stage27_zeroCover _⟩, hasArithmeticInfinityFrame_zero (Fin 1)⟩
  obtain ⟨a, hent, hs, hop, harith⟩ := hf
  have hf : IsStrictEFunction f := ⟨a, hent, hs, hop, harith⟩
  have ha := stage41_actualStrictE_isStrictESeries hf a hs
  have hCoeff : ∃ n, a n ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    funext z
    have hz := hs z
    simp only [h, ZeroMemClass.coe_zero, zero_mul, zero_div] at hz
    exact hz.unique hasSum_zero
  obtain ⟨K, hMem, hNF, n, hr, c, T, UI, E, hSource, _⟩ :=
    stage41_same_selected_fourier_scalarNormalForm a ha hCoeff
  letI : NumberField K := hNF
  letI : Algebra.IsAlgebraic K κ := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  letI : IsAlgClosed k₀ := StrictEUnit.algebraicComplex_isAlgClosed
  let G := PowerSeries.mk (ordinaryBorelFieldCoefficient K a hMem)
  let t := T.map (algebraMap (𝓞 K) K)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X] :=
    fun i j => (UI i j).map (algebraMap (𝓞 K) K)
  let p : Fin (n + 2) → κ[X] := fun j =>
    (sameCompanionScalarTuple (n + 1) hr t U j).map (algebraMap K κ)
  let b := ordinaryReflectionTuple (n + 1) p
  let d := reciprocalCommonDegree (n + 1) b
  let m := reciprocalSourceDegree (n + 1) d b
  let A := reciprocalSourceArray (n + 1) d b
  let F := stage53_fourierCoeff A
  obtain ⟨S⟩ := selectedFuchsSourceData_fourier_scalarNormalForm G a (algebraMap K κ) n hr c T UI E hSource
  have hPhase (a : κ) : BorelReciprocalPhaseFaceData (n + 1) p a :=
    selectedFuchsSourceData_reciprocalPhaseData G _ n hr c T UI E hSource a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpTop, hpReg, _, _, _, hm, hFinite, hCorner, _, _, hEq⟩ := hSource
  have hc : stage61_fourierCorner A ≠ 0 := stage61_fourierCorner_ne_zero A hCorner
  have hLead := actualFourier_leading_monomial A hFinite
  let D := stage33_arithmeticFrame_of_scalarNormalForm m (n + 1) (stage61_fourierCorner A) F hc hLead hm S
  have hODE : Stage28MonomialLeadingODE k₀ m (n + 1) (stage61_fourierCorner A) F f := by
    rw [← stage41_strictSeriesFunction_eq_of_representation harith f hs]
    exact ⟨hc, hLead, (stage41_strictSeries_polynomial_ode_iff harith _ _).mp hEq⟩
  refine ⟨m, D, hm, ⟨⟨stage28_derivativeJet m f, stage28_derivativeJet_strict hf m,
    stage28_derivativeJet_solution k₀ m (n + 1) (stage61_fourierCorner A) F f hODE,
    ⟨0, hm⟩, stage28_derivativeJet_zero m hm f⟩⟩, ?_⟩
  exact exists_selectedFourierInfinityFrame k₀ (n + 1) p hpTop hpReg hPhase

end EValuesFactorization
