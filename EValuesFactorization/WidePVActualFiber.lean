import EValuesFactorization.WidePVActualStage
import EValuesFactorization.WideStageSpecialization
import EValuesFactorization.PVCommonDegreeMarkedFiber

/-! Ordinary specialization of the actual ramified Laurent stages. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial k₀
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
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ}
  {Y : Matrix ι ι A₀} {Z : Matrix κ κ A₀}
  (P : RamifiedFundamental F Y) (U : RamifiedFundamental G Z)

local notation "S₀" => (wideFrobeniusAlgebra F : Type)
local notation "T₀" => (wideFrobeniusAlgebra G : Type)
local notation "V" => wideStageValues
local notation "Q" => RamifiedLogBase k₀
local notation "Stage" => RamifiedRelativeStage k₀
local notation "I" => ramifiedOrdinaryFiberIdeal k₀

private theorem prefactorIdeal_eq (D : Subalgebra R₀ WidePunctured) :
    Ideal.span {algebraMap R₀ D (LaurentPolynomial.T 1) - 1} = wideStageFiberIdeal D := by
  rw [wideStageFiberIdeal, map_sub, map_one]

private def ramifiedOrdinaryPrefactorRingEquiv (k : Type*) [Field k]
    (q : ℕ) (D : Type*) [CommRing D] [Algebra (LaurentPolynomial k) D] :
    (RamifiedRelativeStage k q D ⧸ ramifiedOrdinaryFiberIdeal k q D) ≃+*
      (D ⧸ Ideal.span {algebraMap (LaurentPolynomial k) D (LaurentPolynomial.T 1) - 1}) :=
  (ramifiedOrdinaryFiberEquiv k q D).toRingEquiv

private theorem ramifiedOrdinaryPrefactorRingEquiv_mk (k : Type*) [Field k]
    (q : ℕ) (D : Type*) [CommRing D] [Algebra (LaurentPolynomial k) D] (s : D) :
    ramifiedOrdinaryPrefactorRingEquiv k q D (Ideal.Quotient.mk _
      (s ⊗ₜ[LaurentPolynomial k] (1 : RamifiedLogBase k q))) = Ideal.Quotient.mk _ s :=
  ramifiedOrdinaryFiberEquiv_class k q D s

private def ramifiedOrdinaryPrefactorEquiv (D : Subalgebra R₀ WidePunctured) (q : ℕ) :
    (Stage q D ⧸ I q D) ≃ₐ[k₀] (D ⧸ wideStageFiberIdeal D) := by
  let e := ramifiedOrdinaryPrefactorRingEquiv k₀ q D
  let g := Ideal.quotEquivOfEq (prefactorIdeal_eq D)
  refine AlgEquiv.ofRingEquiv (f := e.trans g) fun c => ?_
  change g (ramifiedOrdinaryPrefactorRingEquiv k₀ q D
    (Ideal.Quotient.mk _ (algebraMap k₀ D c ⊗ₜ[R₀] (1 : Q q)))) =
      Ideal.Quotient.mk _ (algebraMap k₀ D c)
  rw [ramifiedOrdinaryPrefactorRingEquiv_mk]
  rfl

private theorem ramifiedOrdinaryPrefactorEquiv_mk (D : Subalgebra R₀ WidePunctured)
    (q : ℕ) (s : D) :
    ramifiedOrdinaryPrefactorEquiv D q (Ideal.Quotient.mk _ (s ⊗ₜ[R₀] (1 : Q q))) =
      Ideal.Quotient.mk _ s := by
  change (Ideal.quotEquivOfEq (prefactorIdeal_eq D)) (ramifiedOrdinaryPrefactorRingEquiv k₀ q D
    (Ideal.Quotient.mk _ (s ⊗ₜ[R₀] (1 : Q q)))) = Ideal.Quotient.mk _ s
  rw [ramifiedOrdinaryPrefactorRingEquiv_mk]
  rfl

/-- Specializing the literal relative tensor gives the actual complex value algebra. -/
def widePVActualFiberValueEquiv :
    (Stage P.degree S₀ ⧸ I P.degree S₀) ≃ₐ[k₀] V (wideFrobeniusAlgebra F) :=
  (ramifiedOrdinaryPrefactorEquiv (wideFrobeniusAlgebra F) P.degree).trans
    (wideStageSpecializationEquiv (wideFrobeniusAlgebra F) (wideFrobeniusAlgebra_stable F))

theorem widePVActualFiberValueEquiv_prefactor (s : S₀) :
    widePVActualFiberValueEquiv P (Ideal.Quotient.mk _ (s ⊗ₜ[R₀] (1 : Q P.degree))) =
      ⟨wideStageEvaluation (wideFrobeniusAlgebra F) s, ⟨s.val, s.property, rfl⟩⟩ := by
  rw [widePVActualFiberValueEquiv, AlgEquiv.trans_apply,
    ramifiedOrdinaryPrefactorEquiv_mk, wideStageSpecializationEquiv_mk,
    wideStageSpecialization_apply]

private theorem widePVActualFiber_prefactor_surjective
    (x : Stage P.degree S₀ ⧸ I P.degree S₀) :
    ∃ s : S₀, x = Ideal.Quotient.mk _ (s ⊗ₜ[R₀] (1 : Q P.degree)) := by
  let e := ramifiedOrdinaryPrefactorEquiv (wideFrobeniusAlgebra F) P.degree
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e x)
  exact ⟨s, e.injective (hs.symm.trans
    (ramifiedOrdinaryPrefactorEquiv_mk (wideFrobeniusAlgebra F) P.degree s).symm)⟩

/-- On literal value stages the common-degree transition is inclusion. -/
theorem widePVActualFiberValueEquiv_transition
    (h : wideFrobeniusAlgebra F ≤ wideFrobeniusAlgebra G)
    {r : ℕ} (hpr : P.degree ∣ r) (hqr : U.degree ∣ r)
    (x : Stage P.degree S₀ ⧸ I P.degree S₀) :
    widePVActualFiberValueEquiv U (ramifiedOrdinaryFiberMapOfCommonDegree k₀ hpr hqr
      (ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion h)) x) =
      Subalgebra.inclusion (wideStageValues_mono h) (widePVActualFiberValueEquiv P x) := by
  obtain ⟨s, rfl⟩ := widePVActualFiber_prefactor_surjective P x
  let f := Subalgebra.inclusion h
  let fᵣ := ramifiedRelativeSameBaseMap k₀ (q := r) f
  let x := Ideal.Quotient.mk (I P.degree S₀) (s ⊗ₜ[R₀] (1 : Q P.degree))
  have hclass : ramifiedOrdinaryFiberMapOfCommonDegree k₀ hpr hqr fᵣ x =
      Ideal.Quotient.mk (I U.degree T₀) (f s ⊗ₜ[R₀] (1 : Q U.degree)) := by
    apply (ramifiedOrdinaryFiberRefinementEquiv k₀ (S := T₀) hqr).injective
    change ramifiedOrdinaryFiberRefinement k₀ hqr (AlgHom.id R₀ T₀)
        (ramifiedOrdinaryFiberMapOfCommonDegree k₀ hpr hqr fᵣ x) =
      ramifiedOrdinaryFiberRefinement k₀ hqr (AlgHom.id R₀ T₀)
        (Ideal.Quotient.mk _ (f s ⊗ₜ[R₀] (1 : Q U.degree)))
    rw [ramifiedOrdinaryFiberMapOfCommonDegree_refined]
    change Ideal.Quotient.mk (I r T₀)
        (fᵣ (ramifiedRelativeStageRefinement k₀ hpr (AlgHom.id R₀ S₀) (s ⊗ₜ[R₀] (1 : Q P.degree)))) =
      Ideal.Quotient.mk (I r T₀)
        (ramifiedRelativeStageRefinement k₀ hqr (AlgHom.id R₀ T₀) (f s ⊗ₜ[R₀] (1 : Q U.degree)))
    simp only [fᵣ, ramifiedRelativeStageRefinement, ramifiedRelativeSameBaseMap,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    change Ideal.Quotient.mk (I r T₀)
        (Algebra.TensorProduct.map f (AlgHom.id R₀ (Q r)) (s ⊗ₜ[R₀] (1 : Q r))) =
      Ideal.Quotient.mk (I r T₀) (f s ⊗ₜ[R₀] (1 : Q r))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change widePVActualFiberValueEquiv U (ramifiedOrdinaryFiberMapOfCommonDegree k₀ hpr hqr fᵣ x) = _
  rw [hclass, widePVActualFiberValueEquiv_prefactor, widePVActualFiberValueEquiv_prefactor]
  rfl

end

end EValuesFactorization
