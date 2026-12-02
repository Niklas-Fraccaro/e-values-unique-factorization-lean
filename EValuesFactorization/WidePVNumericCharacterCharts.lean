import EValuesFactorization.WidePVNumericalChart
import EValuesFactorization.WidePVCoactionTransport
import EValuesFactorization.WidePVPhaseTower

/-! The compatible numerical charts compute the same characters as the
matrix PV charts used for exponential phase coverage. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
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
  actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing widePVGroupTensorRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
  widePVGroupTensorNonAssocSemiring widePVGroupCoordinateRing
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
  actualPVCandidateRing actualPVCandidateAlgebra actualPVCandidateBaseModule
  actualPVCandidateGround actualPVCandidateGroundAction actualPVCandidateGroundModule actualPVCandidateGroundTower

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀}
  (P : RamifiedFundamental F Y)

local notation "D₀" => wideFrobeniusAlgebra F
local notation "V₀" => wideStageValues D₀
local notation "Q₀" => RamifiedLogBase k₀ P.degree
local notation "T₀" => RamifiedRelativeStage k₀ P.degree D₀
local notation "d₀" => wideCommonRamificationDerivation D₀ P.degree
  (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F)
local notation "H₀" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ P.degree) d₀
  (widePVActualStageDerivation_algebraMap P)

/-- The marked point of the ramified tensor, viewed on the matrix candidate. -/
def widePVActualCandidatePoint (p : V₀ →ₐ[k₀] k₀) : P.candidate →ₐ[kL] kL :=
  (widePVActualValuePoint P p).comp ((widePVActualStageEquiv P).symm.restrictScalars k₀).toAlgHom

theorem widePVActualCandidatePoint_over_base (p : V₀ →ₐ[k₀] k₀) :
    (widePVActualCandidatePoint P p).comp (IsScalarTower.toAlgHom kL (LaurentLogBase kL) P.candidate) =
      laurentLogBasePoint kL := by
  apply AlgHom.ext
  intro b
  change widePVActualValuePoint P p ((widePVActualStageEquiv P).symm
    (algebraMap Q₀ P.candidate b)) = ramifiedLogMarkedPoint k₀ P.degree b
  rw [(widePVActualStageEquiv P).symm.commutes]
  exact DFunLike.congr_fun (widePVActualValuePoint_over_base P p) b

/-- On a marked numerical stage, the matrix chart and the relative chart
are the same coordinates. -/
theorem widePVActualNumericalChart_eq_markedChart (p : V₀ →ₐ[k₀] k₀) (v : V₀) :
    widePVActualNumericalChart P p v =
      widePVMarkedChart P (widePVActualCandidatePoint P p)
        (widePVActualCandidatePoint_over_base P p) ((widePVFiberValueAlgEquiv P).symm v) := by
  letI : HopfAlgebra kL (widePVGroup P) := widePVGroupHopf P
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI := widePVActualStageHopf P
  obtain ⟨s, rfl⟩ := wideStageSpecialization_surjective D₀ v
  let a := widePVActualFiberValueEquiv P
  let b := widePVFiberValueAlgEquiv P
  let x : T₀ := s ⊗ₜ[R₀] (1 : Q₀)
  let E := widePVActualStageEquiv P
  let j := (widePVActualStageGroupEquiv P).toAlgEquiv
  let q := widePVActualValuePoint P p
  let q' : P.candidate →ₐ[k₀] k₀ := widePVActualCandidatePoint P p
  have ha : a.symm (wideStageSpecialization D₀ s) = Ideal.Quotient.mk _ x := by
    apply a.injective
    rw [a.apply_symm_apply]
    exact (widePVActualFiberValueEquiv_prefactor P s).symm
  have hb : b.symm (wideStageSpecialization D₀ s) = Ideal.Quotient.mk _ (E x) := by
    apply b.injective
    rw [b.apply_symm_apply]
    apply Subtype.ext
    change (wideStageEvaluation D₀ s : ℂ) = (widePVFiberEmbedding P
      (Ideal.Quotient.mk _ (wideRamifiedStageEquiv P (s ⊗ₜ[R₀] (1 : Q₀)))) : ℂ)
    rw [widePVFiberEmbedding_prefactor]
  have hpoint (y : T₀) : q' (E y) = q y := by
    change q (E.symm (E y)) = q y
    rw [E.symm_apply_apply]
  have heval :
      (pointTensorEval q' (widePVGroup P)).comp
        (Algebra.TensorProduct.map (E.restrictScalars k₀).toAlgHom j.toAlgHom) =
      j.toAlgHom.comp (pointTensorEval q H₀) := by
    apply Algebra.TensorProduct.ext'
    intro y h
    change pointTensorEval q' (widePVGroup P) (E y ⊗ₜ[k₀] j h) =
      j (pointTensorEval q H₀ (y ⊗ₜ[k₀] h))
    rw [pointTensorEval_tmul, pointTensorEval_tmul, hpoint]
    rw [Algebra.smul_def (R := k₀) (A := widePVGroup P),
      Algebra.smul_def (R := k₀) (A := H₀), map_mul, j.commutes]
  change j (ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor P) q
      (widePVActualValuePoint_over_base P p) (a.symm (wideStageSpecialization D₀ s))) =
    widePVMarkedChart P q' (widePVActualCandidatePoint_over_base P p) (b.symm (wideStageSpecialization D₀ s))
  rw [ha, hb, ramifiedMarkedOrdinaryFiberChart_mk, widePVMarkedChart_mk, widePVActualStageEquiv_coaction]
  exact (DFunLike.congr_fun heval ((widePVActualStageTorsor P).coaction x)).symm

/-- The chart's inverse realizes group coordinates in the actual complex value ring. -/
def widePVActualNumericalEmbedding (p : V₀ →ₐ[k₀] k₀) : widePVGroup P →ₐ[k₀] ℂ :=
  (V₀).val.comp (widePVActualNumericalChart P p).symm.toAlgHom

theorem widePVActualNumericalEmbedding_injective (p : V₀ →ₐ[k₀] k₀) :
    Function.Injective (widePVActualNumericalEmbedding P p) :=
  Subtype.val_injective.comp (widePVActualNumericalChart P p).symm.injective

theorem widePVActualNumericalEmbedding_eq_marked (p : V₀ →ₐ[k₀] k₀) :
    widePVActualNumericalEmbedding P p =
      widePVGroupNumerical P (widePVMarkedChart P (widePVActualCandidatePoint P p)
        (widePVActualCandidatePoint_over_base P p)) := by
  let a := widePVActualNumericalChart P p
  let b := widePVMarkedChart P (widePVActualCandidatePoint P p)
    (widePVActualCandidatePoint_over_base P p)
  let c := widePVFiberValueAlgEquiv P
  apply AlgHom.ext
  intro x
  obtain ⟨v, rfl⟩ := a.surjective x
  change (a.symm (a v) : ℂ) = widePVGroupNumerical P b (a v)
  rw [a.symm_apply_apply]
  have h : a v = b (c.symm v) := widePVActualNumericalChart_eq_markedChart P p v
  rw [h, widePVGroupNumerical_chart]
  change (v : ℂ) = (c (c.symm v) : ℂ)
  rw [c.apply_symm_apply]

theorem widePVActualNumericalEmbedding_unit (p : V₀ →ₐ[k₀] k₀) (u : (widePVGroup P)ˣ) :
    IsAlgebraicScalarExp (widePVActualNumericalEmbedding P p (u : widePVGroup P)) := by
  rw [widePVActualNumericalEmbedding_eq_marked]
  exact widePVGroupNumerical_unit P _ u

end

end EValuesFactorization
