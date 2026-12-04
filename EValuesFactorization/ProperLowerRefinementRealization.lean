import EValuesFactorization.MarkedFormalKummerBase

/-! The selected old stage is represented at the common degree by
its own native refinement. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped LaurentSeries TensorProduct

private theorem tensorRefinementMap_eq {R A B C E : Type*}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (r : B →ₐ[R] C) (p : A ⊗[R] C →+* E) (p₀ : A ⊗[R] B →+* E) (t : E →+* E)
    (hl : ∀ x : A, p (x ⊗ₜ[R] (1 : C)) = t (p₀ (x ⊗ₜ[R] (1 : B))))
    (hr : ∀ b : B, p ((1 : A) ⊗ₜ[R] r b) = t (p₀ ((1 : A) ⊗ₜ[R] b)))
    (a : A ⊗[R] B) :
    p (Algebra.TensorProduct.map (AlgHom.id R A) r a) = t (p₀ a) := by
  let e := Algebra.TensorProduct.map (AlgHom.id R A) r
  have hl' (x : A) : (p.comp e.toRingHom) (x ⊗ₜ[R] (1 : B)) =
      (t.comp p₀) (x ⊗ₜ[R] (1 : B)) := by
    change p (x ⊗ₜ[R] r 1) = _
    rw [map_one]
    exact hl x
  exact tensorRingHom_eq_of_factors (p.comp e.toRingHom) (t.comp p₀) hl' hr a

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
  let r := ramifiedLogBaseRefinement k (dvd_mul_right q m)
  let t := TateDisk.formalRatFuncExpand k m hm
  let p := wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm)
  let p₀ := wideCommonRamificationRealization S q hq
  have hl (x : S) : p (x ⊗ₜ[R] (1 : Q (q * m))) = t (p₀ (x ⊗ₜ[R] (1 : Q q))) :=
    (wideCommonRamificationRealization_left S (q * m) (Nat.mul_pos hq hm) x).trans
      ((wideRamifiedTaylor_powerCover hq hm x.val).symm.trans
        (congrArg t (wideCommonRamificationRealization_left S q hq x).symm))
  have hr (b : Q q) : p ((1 : S) ⊗ₜ[R] r b) = t (p₀ ((1 : S) ⊗ₜ[R] b)) :=
    (wideCommonRamificationRealization_right S (q * m) (Nat.mul_pos hq hm) (r b)).trans
      ((formalKummerLog_refinement k hq hm b).trans
        (congrArg t (wideCommonRamificationRealization_right S q hq b).symm))
  change p (Algebra.TensorProduct.map (AlgHom.id R S) r a) = t (p₀ a)
  clear_value p p₀ t r
  exact @tensorRefinementMap_eq R S (Q q) (Q (q * m)) V
    _ _ _ _ _ _ _ _ r p.toRingHom p₀.toRingHom t hl hr a

end

end EValuesFactorization
