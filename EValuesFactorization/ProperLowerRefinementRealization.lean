import EValuesFactorization.MarkedFormalKummerBase

/-! The selected old stage is represented at the common degree by
its own native refinement. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped LaurentSeries TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k
local notation "V" => RatFunc (LaurentSeries k)
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k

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
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Actual native refinement and the literal formal power expansion
give the same embedding on every original stage element. -/
theorem wideCommonRamificationRealization_refinement
    (S : Subalgebra R WidePunctured) {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (a : P q S) :
    wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm)
      (ramifiedRelativeStageRefinement k (dvd_mul_right q m) (AlgHom.id R S) a) =
      TateDisk.formalRatFuncExpand k m hm (wideCommonRamificationRealization S q hq a) := by
  let e := ramifiedRelativeStageRefinement k (dvd_mul_right q m) (AlgHom.id R S)
  let f := (wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm)).toRingHom.comp e.toRingHom
  let g := (TateDisk.formalRatFuncExpand k m hm).comp (wideCommonRamificationRealization S q hq).toRingHom
  have hl (x : S) : f (x ⊗ₜ[R] (1 : Q q)) = g (x ⊗ₜ[R] (1 : Q q)) := by
    change wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm)
        (x ⊗ₜ[R] ramifiedLogBaseRefinement k (dvd_mul_right q m) (1 : Q q)) =
      TateDisk.formalRatFuncExpand k m hm (wideCommonRamificationRealization S q hq (x ⊗ₜ[R] (1 : Q q)))
    rw [map_one, wideCommonRamificationRealization_left, wideCommonRamificationRealization_left]
    exact (wideRamifiedTaylor_powerCover hq hm x.val).symm
  have hr (b : Q q) : f ((1 : S) ⊗ₜ[R] b) = g ((1 : S) ⊗ₜ[R] b) := by
    change wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm)
        ((1 : S) ⊗ₜ[R] ramifiedLogBaseRefinement k (dvd_mul_right q m) b) =
      TateDisk.formalRatFuncExpand k m hm (wideCommonRamificationRealization S q hq ((1 : S) ⊗ₜ[R] b))
    rw [wideCommonRamificationRealization_right, wideCommonRamificationRealization_right]
    exact formalKummerLog_refinement k hq hm b
  change f a = g a
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    have h : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : Q q)) * ((1 : S) ⊗ₜ[R] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul, hl, hr]

end

end EValuesFactorization
