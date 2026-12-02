import EValuesFactorization.WidePVNumericalEmbedding
import EValuesFactorization.CofinalExponentialUnits
import EValuesFactorization.CharacterCoefficientAlgebra

/-! Characters with a prescribed phase in the actual ramified relative chart. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

private theorem exists_normalizedGrouplike_of_mapped_evaluation
    {H G : Type*} [CommRing H] [CommRing G] [Bialgebra k₀ H] [Bialgebra k₀ G]
    (θ : H →ₐc[k₀] G) (j : G →ₐ[k₀] ℂ) (v : ℂ)
    (h : ∃ (χ : normalizedGrouplikeUnits (k := k₀) (H := H)) (c : k₀), c ≠ 0 ∧
      j (θ (χ.val : H)) = (c : ℂ) * v) :
    ∃ (χ : normalizedGrouplikeUnits (k := k₀) (H := G)) (c : k₀), c ≠ 0 ∧
      j (χ.val : G) = (c : ℂ) * v := by
  obtain ⟨χ, c, hc, hχ⟩ := h
  let χ' := normalizedGrouplikeUnitsMap (θ : H →ₐ[k₀] G) (map_mem_normalizedGrouplikeUnits θ) χ
  refine ⟨χ', c, hc, ?_⟩
  change j (θ (χ.val : H)) = (c : ℂ) * v
  exact hχ

local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL
local notation "R₀" => LaurentPolynomial k₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction
  wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
  actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
  widePVGroupCoordinateRing
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀}
  (P : RamifiedFundamental F Y)

local notation "D₀" => wideFrobeniusAlgebra F
local notation "V₀" => wideStageValues D₀
local notation "Q₀" => RamifiedLogBase k₀ P.degree
local notation "T₀" => RamifiedRelativeStage k₀ P.degree D₀
local notation "h₊" => Nat.pos_of_ne_zero P.positive
local notation "hs" => wideFrobeniusAlgebra_stable F
local notation "d₀" => wideCommonRamificationDerivation D₀ P.degree h₊ hs
local notation "H₀" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ P.degree) d₀
  (widePVActualStageDerivation_algebraMap P)

private theorem widePVActualChart_evaluate_prefactor (p : V₀ →ₐ[k₀] k₀) (s : D₀) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI := widePVActualStageHopf P
    widePVActualNumericalChart P p (wideStageSpecialization D₀ s) =
      (widePVActualStageGroupEquiv P)
        (pointTensorEval (widePVActualValuePoint P p) H₀
          ((widePVActualStageTorsor P).coaction (s ⊗ₜ[R₀] (1 : Q₀)))) := by
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI := widePVActualStageHopf P
  let e := widePVActualFiberValueEquiv P
  let eG := widePVActualStageGroupEquiv P
  let q := widePVActualValuePoint P p
  let hq := widePVActualValuePoint_over_base P p
  let X := widePVActualStageTorsor P
  let c := ramifiedMarkedOrdinaryFiberChart k₀ X q hq
  let x : T₀ := s ⊗ₜ[R₀] (1 : Q₀)
  have he : e.symm (wideStageSpecialization D₀ s) =
      Ideal.Quotient.mk _ x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (widePVActualFiberValueEquiv_prefactor P s).symm
  calc
    _ = eG (c (e.symm (wideStageSpecialization D₀ s))) :=
      widePVActualNumericalChart_apply (F := F) (Y := Y) P p (wideStageSpecialization D₀ s)
    _ = _ := congrArg eG ((congrArg c he).trans (ramifiedMarkedOrdinaryFiberChart_mk k₀ X q hq x))

private theorem widePVActualEmbedding_evaluate_prefactor (p : V₀ →ₐ[k₀] k₀) (s : D₀) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI := widePVActualStageHopf P
    let θ := (widePVActualStageGroupEquiv P).toBialgHom
    let q := widePVActualValuePoint P p
    (widePVActualNumericalEmbedding P p).comp θ
      (pointTensorEval q H₀ ((widePVActualStageTorsor P).coaction (s ⊗ₜ[R₀] (1 : Q₀)))) =
      (wideStageSpecialization D₀ s : ℂ) := by
  intro θ q
  exact (congrArg (widePVActualNumericalEmbedding P p)
    (widePVActualChart_evaluate_prefactor P p s)).symm.trans
      (widePVActualNumericalEmbedding_chart P p (wideStageSpecialization D₀ s))

set_option maxHeartbeats 5200000 in
/-- Every exponential unit present in the Laurent prefactors is a nonzero
algebraic multiple of a normalized character in the literal numerical chart. -/
theorem exists_widePVActualNormalizedGrouplike_with_phase
    (p : V₀ →ₐ[k₀] k₀) (b : k₀)
    (hb : wideLaurentExponential b ∈ D₀) (hn : wideLaurentExponential (-b) ∈ D₀) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    ∃ (χ : normalizedGrouplikeUnits (k := k₀) (H := widePVGroup P)) (c : k₀), c ≠ 0 ∧
      widePVActualNumericalEmbedding P p (χ.val : widePVGroup P) =
        (c : ℂ) * Complex.exp (b : ℂ) := by
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI := widePVActualStageHopf P
  letI : Algebra Q₀ T₀ := actualPVBaseAlgebra P
  letI : Nontrivial T₀ := (wideCommonRamification_isDomain D₀ P.degree h₊).toNontrivial
  let u := wideLaurentExponentialUnit D₀ b hb hn
  let incl : D₀ →ₐ[R₀] T₀ := Algebra.TensorProduct.includeLeft
  let w : T₀ˣ := Units.map incl.toMonoidHom u
  let a : Q₀ := algebraMap R₀ Q₀ (C b * T 1)
  letI : Mul T₀ := (wideCommonTensorRing D₀ P.degree).toMul
  have hw : d₀ (w : T₀) = algebraMap Q₀ T₀ a * (w : T₀) :=
    wideCommonRamificationDerivation_exponentialUnit D₀ P.degree h₊ hs b u rfl
  let X := widePVActualStageTorsor P
  let hX := widePVActualStageTorsor_differential P
  let hC := wideCommonRamification_constants D₀ P.degree h₊ hs
  let θ := (widePVActualStageGroupEquiv P).toBialgHom
  let q := widePVActualValuePoint P p
  let g : H₀ →ₐ[k₀] ℂ := (widePVActualNumericalEmbedding P p).comp θ
  have hv : g (pointTensorEval q H₀ (X.coaction (w : T₀))) = Complex.exp (b : ℂ) :=
    (widePVActualEmbedding_evaluate_prefactor P p (u : D₀)).trans
      (wideLaurentExponentialUnit_evaluate D₀ b hb hn)
  exact exists_normalizedGrouplike_of_mapped_evaluation θ (widePVActualNumericalEmbedding P p)
    (Complex.exp (b : ℂ))
    (exists_normalizedGrouplike_of_firstOrder_exponential_value X d₀ hX hC w a hw q g b hv)

end

end EValuesFactorization
