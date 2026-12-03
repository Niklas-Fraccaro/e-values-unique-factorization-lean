import EValuesFactorization.WidePVActualStage

/-! The proper lower quotient is embedded through the original native
ramified stage into the same marked formal PV candidate. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ
local notation "Q" => LaurentLogBase κ
local notation "A₀" => subfieldEntireFunctionAlgebra (IntermediateField.toSubfield (algebraicClosure ℚ ℂ))

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
  actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVCandidateRing actualPVCandidateAlgebra actualPVCandidateGround
  actualPVCandidateGroundTower
attribute [local instance 4000] Algebra.toModule

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι A₀} (W : RamifiedFundamental F Y)

local notation "P" => RamifiedRelativeStage κ W.degree (wideFrobeniusAlgebra F)
local notation "D" => wideCommonRamificationDerivation (wideFrobeniusAlgebra F) W.degree
  (Nat.pos_of_ne_zero W.positive) (wideFrobeniusAlgebra_stable F)

/-- The candidate embedding of the proper lower quotient agrees with the
literal native embedding and the original Laurent base. -/
theorem exists_properLowerCandidateEmbedding
    (A : Subalgebra R P) (δ : Derivation κ A A)
    (hδ : ∀ a, A.val (δ a) = D (A.val a)) :
    ∃ j : A →ₐ[κ] W.candidate,
      Injective j ∧ (∀ a, j a = widePVActualStageEquiv W (A.val a)) ∧
      (∀ a, widePVCandidateDerivation W (j a) = j (δ a)) ∧
      ∀ a : R, j (algebraMap R A a) =
        algebraMap Q W.candidate (stage17_laurentBasePullback κ W.degree a) := by
  let e := widePVActualStageEquiv W
  let j := (e.toAlgHom.restrictScalars κ).comp (A.val.restrictScalars κ)
  refine ⟨j, e.injective.comp Subtype.val_injective, fun _ => rfl, ?_, ?_⟩
  · intro a
    exact (widePVActualStageEquiv_differential W (A.val a)).trans (congrArg e (hδ a).symm)
  · intro a
    change e (algebraMap R P a) = _
    rw [IsScalarTower.algebraMap_apply R (RamifiedLogBase κ W.degree) P, e.commutes]
    apply congrArg (algebraMap Q W.candidate)
    change (Polynomial.C (WideE.kummer κ W.degree a) : Q) = stage17_laurentBasePullback κ W.degree a
    apply congrArg Polynomial.C
    let g : R →ₐ[κ] R := ⟨stage17_laurentPowerPullback κ W.degree, fun c => by
      change LaurentPolynomial.eval₂ LaurentPolynomial.C (stage17_laurentCoordinateUnit κ ^ W.degree)
        (LaurentPolynomial.C c) = LaurentPolynomial.C c
      rw [LaurentPolynomial.eval₂_C]⟩
    have h : WideE.kummerAlgHom κ W.degree = g := by
      apply WideE.laurentAlgHom_ext
      change WideE.kummer κ W.degree (LaurentPolynomial.T 1) =
        LaurentPolynomial.eval₂ LaurentPolynomial.C (stage17_laurentCoordinateUnit κ ^ W.degree)
          (LaurentPolynomial.T 1)
      rw [WideE.kummer_T, mul_one, LaurentPolynomial.eval₂_T, zpow_one]
      change LaurentPolynomial.T (W.degree : ℤ) =
        ((stage17_laurentCoordinateUnit κ : R) ^ W.degree)
      rw [stage17_laurentCoordinateUnit_val, LaurentPolynomial.T_pow, mul_one]
    exact AlgHom.congr_fun h a

end

end EValuesFactorization
