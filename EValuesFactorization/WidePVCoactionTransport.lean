import EValuesFactorization.WidePVActualStage

/-! The matrix and Laurent realizations have the same relative PV action. -/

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
  actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing widePVGroupTensorRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
  widePVGroupTensorNonAssocSemiring widePVGroupCoordinateRing
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
  actualPVCandidateRing actualPVCandidateAlgebra actualPVCandidateBaseModule
  actualPVCandidateGround actualPVCandidateGroundAction actualPVCandidateGroundModule actualPVCandidateGroundTower

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀}
  (P : RamifiedFundamental F Y)

local notation "T₀" => RamifiedRelativeStage k₀ P.degree (wideFrobeniusAlgebra F)
local notation "δ₀" => ramifiedLogEulerDerivation k₀ P.degree
local notation "D₀" => wideCommonRamificationDerivation (wideFrobeniusAlgebra F) P.degree
  (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F)

/-- Identification of the two presentations intertwines the full coactions
on the actual solution algebras. -/
theorem widePVActualStageEquiv_coaction (x : T₀) :
    letI : HopfAlgebra kL (widePVGroup P) := widePVGroupHopf P
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI := widePVActualStageHopf P
    (widePVTorsor P).coaction (widePVActualStageEquiv P x) =
      Algebra.TensorProduct.map ((widePVActualStageEquiv P).restrictScalars k₀).toAlgHom
        (widePVActualStageGroupEquiv P).toAlgEquiv.toAlgHom ((widePVActualStageTorsor P).coaction x) := by
  let e := widePVActualStageEquiv P
  exact DFunLike.congr_fun
    (pvConstantMap_coaction δ₀ D₀ (widePVCandidateDerivation P)
      (widePVActualStageDerivation_algebraMap P) (widePVCandidateDerivation_algebraMap P)
      e.toAlgHom (widePVActualStageEquiv_differential P)
      (widePVActualStageConstantMultiplication_bijective P)
      (widePVCandidateConstantMultiplication_bijective P)) x

end

end EValuesFactorization
