import EValuesFactorization.WidePVGroup
import EValuesFactorization.WideCommonRamification
import EValuesFactorization.WideRamificationBaseChange
import EValuesFactorization.PVEquivTransport

/-! The matrix PV candidate and the actual relative stage are the same differential algebra. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial k₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra (IntermediateField.toSubfield (algebraicClosure ℚ ℂ)))}
  (P : RamifiedFundamental F Y)

local notation "S₀" => (wideFrobeniusAlgebra F : Type)
local notation "Q₀" => RamifiedLogBase k₀ P.degree
local notation "T₀" => RamifiedRelativeStage k₀ P.degree S₀

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure

local instance (priority := 3500) actualPVBaseAlgebra : Algebra Q₀ T₀ :=
  Algebra.TensorProduct.rightAlgebra (R := R₀) (A := S₀) (B := Q₀)

local instance (priority := 3500) actualPVBaseModule : Module Q₀ T₀ := (actualPVBaseAlgebra P).toModule
local instance (priority := 3500) actualPVBaseAction : SMul Q₀ T₀ := (actualPVBaseAlgebra P).toSMul

local instance (priority := 3500) actualPVTensorSquareRing : CommRing (T₀ ⊗[Q₀] T₀) :=
  Algebra.TensorProduct.instCommRing (R := Q₀) (A := T₀) (B := T₀)
local instance (priority := 4000) actualPVTensorSquareSemiring : NonAssocSemiring (T₀ ⊗[Q₀] T₀) :=
  (actualPVTensorSquareRing P).toNonAssocSemiring

local instance (priority := 3000) actualPVCandidateRing : CommRing P.candidate := P.candidate.toCommRing
local instance (priority := 3000) actualPVCandidateAlgebra : Algebra Q₀ P.candidate := P.candidate.algebra
local instance (priority := 3000) actualPVCandidateBaseModule : Module Q₀ P.candidate :=
  (actualPVCandidateAlgebra P).toModule
local instance (priority := 3000) actualPVCandidateGround : Algebra k₀ P.candidate :=
  (P.candidate.restrictScalars kL).algebra
local instance (priority := 3000) actualPVCandidateGroundAction : SMul k₀ P.candidate :=
  (actualPVCandidateGround P).toSMul
local instance (priority := 3000) actualPVCandidateGroundModule : Module k₀ P.candidate :=
  (actualPVCandidateGround P).toModule
local instance (priority := 3000) actualPVCandidateGroundTower : IsScalarTower k₀ Q₀ P.candidate :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext
    (IsScalarTower.algebraMap_apply kL (LaurentLogBase kL) (RatFunc (LaurentSeries kL)) c)

private theorem widePVBaseEquiv_apply_as_polynomial (a : RamifiedLogBase k₀ P.degree) :
    widePVBaseEquiv P.degree a = (show LaurentLogBase k₀ from a) := by
  change a.map (RingHom.id (LaurentPolynomial k₀)) = a
  exact Polynomial.map_id

/-- The original matrix PV algebra is the actual Laurent prefactor algebra after base extension. -/
def widePVActualStageEquiv : T₀ ≃ₐ[Q₀] P.candidate :=
  AlgEquiv.ofRingEquiv (f := wideRamifiedStageEquiv P) fun q => by
    let a : RamifiedLogBase k₀ P.degree := q
    apply Subtype.ext
    change (wideRamifiedStageEquiv P ((1 : S₀) ⊗ₜ[R₀] a)).val = _
    rw [wideRamifiedStageEquiv_coe, wideRamifiedStageMap_right, widePVBaseEquiv_apply_as_polynomial P a]
    rfl

private theorem widePVActualStageEquiv_realization (x : T₀) :
    (widePVActualStageEquiv P x).val =
      wideCommonRamificationRealization (wideFrobeniusAlgebra F) P.degree (Nat.pos_of_ne_zero P.positive) x :=
  wideRamifiedStageEquiv_coe P x

/-- The comparison identifies the actual Euler derivation with the matrix PV derivation. -/
theorem widePVActualStageEquiv_differential (x : T₀) :
    widePVCandidateDerivation P (widePVActualStageEquiv P x) =
      widePVActualStageEquiv P (wideCommonRamificationDerivation (wideFrobeniusAlgebra F) P.degree
        (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F) x) := by
  apply Subtype.ext
  rw [widePVCandidateDerivation_coe, widePVActualStageEquiv_realization,
    widePVActualStageEquiv_realization]
  exact wideCommonRamificationRealization_differential (wideFrobeniusAlgebra F) P.degree
    (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F) x

local notation "δ₀" => ramifiedLogEulerDerivation k₀ P.degree
local notation "D₀" => wideCommonRamificationDerivation (wideFrobeniusAlgebra F) P.degree
  (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F)

theorem widePVActualStageDerivation_algebraMap (a : Q₀) :
    D₀ (algebraMap Q₀ T₀ a) = algebraMap Q₀ T₀ (δ₀ a) :=
  wideCommonRamificationDerivation_right (wideFrobeniusAlgebra F) P.degree
    (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F) a

theorem widePVActualStage_faithfullyFlat : Module.FaithfullyFlat Q₀ T₀ := by
  letI : Module.FaithfullyFlat Q₀ P.candidate := widePVCandidate_faithfullyFlat P
  exact Module.FaithfullyFlat.of_linearEquiv Q₀ P.candidate (widePVActualStageEquiv P).toLinearEquiv

theorem widePVActualStageConstantMultiplication_bijective :
    Function.Bijective (pvConstantMultiplication δ₀ D₀ (widePVActualStageDerivation_algebraMap P)) :=
  pvConstantMultiplication_bijective_of_algEquiv δ₀ D₀ (widePVCandidateDerivation P)
    (widePVActualStageDerivation_algebraMap P) (widePVCandidateDerivation_algebraMap P)
    (widePVActualStageEquiv P) (widePVActualStageEquiv_differential P)
    (widePVCandidateConstantMultiplication_bijective P)

local notation "H₀" => pvConstantAlgebra δ₀ D₀ (widePVActualStageDerivation_algebraMap P)

local instance (priority := 3000) actualPVConstantsRing : CommRing H₀ := (H₀).toCommRing
local instance (priority := 3000) actualPVConstantsAlgebra : Algebra k₀ H₀ := (H₀).algebra
local instance (priority := 3000) originalPVConstantsRing : CommRing (widePVGroup P) :=
  widePVGroupCoordinateRing P
local instance (priority := 3000) originalPVConstantsAlgebra : Algebra k₀ (widePVGroup P) :=
  (widePVGroup P).algebra

local instance actualPVStageNontrivial : Nontrivial T₀ :=
  (wideCommonRamification_isDomain (wideFrobeniusAlgebra F) P.degree (Nat.pos_of_ne_zero P.positive)).toNontrivial

private theorem widePVActualStage_constants (x : T₀) (hx : D₀ x = 0) :
    ∃ c : k₀, algebraMap k₀ T₀ c = x :=
  wideCommonRamification_constants (wideFrobeniusAlgebra F) P.degree
    (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F) x hx

/-- The group acts through the actual constants of the relative Laurent stage. -/
def widePVActualStageHopf : HopfAlgebra k₀ H₀ :=
  pvConstantHopfAlgebra δ₀ D₀ (widePVActualStageDerivation_algebraMap P)
    (widePVActualStageConstantMultiplication_bijective P) (widePVActualStage_constants P)

def widePVActualStageGroupEquiv :
    letI := widePVActualStageHopf P
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    H₀ ≃ₐc[k₀] widePVGroup P :=
  pvConstantBialgEquivOfAlgEquiv δ₀ D₀ (widePVCandidateDerivation P)
    (widePVActualStageDerivation_algebraMap P) (widePVCandidateDerivation_algebraMap P)
    (widePVActualStageEquiv P) (widePVActualStageEquiv_differential P)
    (widePVActualStageConstantMultiplication_bijective P) (widePVCandidateConstantMultiplication_bijective P)
    (widePVActualStage_constants P) (widePVCandidate_exact_constants P)

theorem widePVActualStageGroup_finiteType : Algebra.FiniteType k₀ H₀ := by
  letI := widePVActualStageHopf P
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  exact (widePVGroup_finiteType P).equiv (widePVActualStageGroupEquiv P).toAlgEquiv.symm

def widePVActualStageTorsor :
    letI := widePVActualStageHopf P
    WideE.AffineHopfTorsor k₀ Q₀ T₀ H₀ :=
  pvConstantsTorsor δ₀ D₀ (widePVActualStageDerivation_algebraMap P)
    (widePVActualStageConstantMultiplication_bijective P) (widePVActualStage_constants P)
    (widePVActualStage_faithfullyFlat P) (widePVActualStageGroup_finiteType P)

theorem widePVActualStageTorsor_differential (x : T₀) :
    letI := widePVActualStageHopf P
    tensorDerivation D₀ ((widePVActualStageTorsor P).coaction x) =
      (widePVActualStageTorsor P).coaction (D₀ x) :=
  pvConstantsTorsor_coaction_differential δ₀ D₀ (widePVActualStageDerivation_algebraMap P)
    (widePVActualStageConstantMultiplication_bijective P) (widePVActualStage_constants P)
    (widePVActualStage_faithfullyFlat P) (widePVActualStageGroup_finiteType P) x

end

end EValuesFactorization
