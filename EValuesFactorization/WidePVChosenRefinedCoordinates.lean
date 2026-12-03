import EValuesFactorization.WidePVRefinedCoordinates

/-! Canonical Hopf coordinates of one actual stage at a refinement. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries Matrix

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure widePVGroupCoordinateRing
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀} (U : RamifiedFundamental G Y)
  {r : ℕ} (hr : 0 < r) (hdiv : U.degree ∣ r)

local notation "S" => wideFrobeniusAlgebra G
local notation "δ" => wideStageEulerDerivation S (wideFrobeniusAlgebra_stable G)
local notation "hδ" => wideStageEulerDerivation_algebraMap S (wideFrobeniusAlgebra_stable G)
local notation "δQ" => ramifiedLogEulerDerivation k₀ r
local notation "δS" => wideCommonRamificationDerivation S r hr (wideFrobeniusAlgebra_stable G)
local notation "hS" => wideCommonRamificationDerivation_right S r hr (wideFrobeniusAlgebra_stable G)
local notation "cS" => wideCommonRamification_constants S r hr (wideFrobeniusAlgebra_stable G)
local notation "C" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ U.degree)
  (wideCommonRamificationDerivation S U.degree (Nat.pos_of_ne_zero U.positive) (wideFrobeniusAlgebra_stable G))
  (widePVActualStageDerivation_algebraMap U)
local notation "E" => ramifiedRelativeBaseChangeEquiv k₀ hdiv («S» := S)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 85000

include U hdiv in
theorem widePVActualStageRefinedMultiplication_bijective :
    Function.Bijective (pvConstantMultiplication δQ δS hS) :=
  Classical.choose (exists_widePVActualStageRefinementHopfEquiv U hr hdiv)

local notation "mS" => widePVActualStageRefinedMultiplication_bijective U hr hdiv

/-- The selected common-degree Hopf comparison is induced by the
chart-one formula. -/
noncomputable def widePVActualStageRefinementHopfEquiv :
    letI : Nontrivial (P r S) := (wideCommonRamification_isDomain S r hr).toNontrivial
    letI := widePVActualStageHopf U
    letI := pvConstantHopfAlgebra δQ δS hS mS cS
    C ≃ₐc[k₀] pvConstantAlgebra δQ δS hS :=
  Classical.choose (Classical.choose_spec (exists_widePVActualStageRefinementHopfEquiv U hr hdiv))

theorem widePVActualStageRefinementHopfEquiv_chart :
    letI : Nontrivial (P r S) := (wideCommonRamification_isDomain S r hr).toNontrivial
    letI := widePVActualStageHopf U
    letI := ramifiedRefinementAlgebra k₀ hdiv
    letI := pvConstantHopfAlgebra δQ δS hS mS cS
    ∀ a : C, (widePVActualStageRefinementHopfEquiv U hr hdiv a : P r S ⊗[Q r] P r S) =
      Algebra.TensorProduct.congr E E
        ((algebraTensorBaseChangeEquiv (k := Q U.degree) (Q r) (P U.degree S) (P U.degree S)).symm
          ((1 : Q r) ⊗ₜ[Q U.degree] (widePVActualStageTorsor U).chart ((1 : P U.degree S) ⊗ₜ[k₀] a))) :=
  Classical.choose_spec (Classical.choose_spec (exists_widePVActualStageRefinementHopfEquiv U hr hdiv))

end EValuesFactorization
