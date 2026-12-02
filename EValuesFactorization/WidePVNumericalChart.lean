import EValuesFactorization.WidePVActualFiberPoints

/-! Marked coordinates on an actual numerical Picard–Vessiot stage. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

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
  actualPVTensorSquareRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
  widePVGroupCoordinateRing
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀} (P : RamifiedFundamental F Y)

local notation "V₀" => wideStageValues (wideFrobeniusAlgebra F)

/-- The relative group coordinates on the literal numerical value algebra. -/
def widePVActualNumericalChart (p : V₀ →ₐ[k₀] k₀) : V₀ ≃ₐ[k₀] widePVGroup P := by
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI := widePVActualStageHopf P
  exact (widePVActualFiberValueEquiv P).symm.trans
    ((ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor P) (widePVActualValuePoint P p)
      (widePVActualValuePoint_over_base P p)).trans (widePVActualStageGroupEquiv P).toAlgEquiv)

theorem widePVActualNumericalChart_apply (p : V₀ →ₐ[k₀] k₀) (v : V₀) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI := widePVActualStageHopf P
    widePVActualNumericalChart P p v =
      (widePVActualStageGroupEquiv P) (ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor P)
        (widePVActualValuePoint P p) (widePVActualValuePoint_over_base P p)
        ((widePVActualFiberValueEquiv P).symm v)) :=
  rfl

end

end EValuesFactorization
