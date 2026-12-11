import EValuesFactorization.LaurentScalarExtension
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RingHom.Finite

/-! Domain factors of scalar Laurent algebras. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- A domain quotient of a finite scalar Laurent algebra comes from the
image of the coefficient algebra, provided the base Laurent ring embeds
in the quotient. -/
theorem exists_scalarModel_of_laurent_domain_quotient
    {K C D : Type} [Field K] [CommRing C] [Algebra K C] [Module.Finite K C]
    [CommRing D] [IsDomain D] [Algebra (LaurentPolynomial K) D]
    (f : (LaurentPolynomial K ⊗[K] C) →ₐ[LaurentPolynomial K] D)
    (hSurj : Function.Surjective f)
    (hInj : Function.Injective (algebraMap (LaurentPolynomial K) D)) :
    let A := LaurentPolynomial K
    letI : Algebra K D := ((algebraMap A D).comp (algebraMap K A)).toAlgebra
    ∃ F : Subalgebra K D, IsField F ∧ Module.Finite K F ∧
      Nonempty ((A ⊗[K] F) ≃ₐ[A] D) := by
  let A := LaurentPolynomial K
  letI : Algebra K D := ((algebraMap A D).comp (algebraMap K A)).toAlgebra
  letI : IsScalarTower K A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let c : C →ₐ[K] D := (f.restrictScalars K).comp Algebra.TensorProduct.includeRight
  let F := c.range
  letI : Module.Finite K F := Module.Finite.of_surjective c.rangeRestrict.toLinearMap c.rangeRestrict_surjective
  letI : Algebra.IsIntegral K F := Algebra.IsIntegral.of_finite K F
  have hField : IsField F := isField_of_isIntegral_of_isField' (Field.toIsField K)
  letI : Field F := hField.toField
  let T := A ⊗[K] F
  let g : T →ₐ[A] D := Algebra.TensorProduct.lift (Algebra.ofId A D) F.val
    (fun _ _ => Commute.all _ _)
  let v : (A ⊗[K] C) →ₐ[A] T := Algebra.TensorProduct.map (AlgHom.id A A) c.rangeRestrict
  have hv : g.comp v = f := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      exact ((g.comp v).commutes a).trans (f.commutes a).symm
    · apply AlgHom.ext
      intro a
      change g (v ((1 : A) ⊗ₜ[K] a)) = f ((1 : A) ⊗ₜ[K] a)
      dsimp only [v, g]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
  have hG : Function.Surjective g := by
    intro d
    obtain ⟨x, rfl⟩ := hSurj d
    exact ⟨v x, DFunLike.congr_fun hv x⟩
  letI : Algebra A (LaurentPolynomial F) := WideE.laurentCoefficientAlgebra K F
  let e := WideE.laurentCoefficientBaseChange K F
  letI : IsDomain T := Function.Injective.isDomain e e.injective
  letI : Algebra.IsIntegral A T := Algebra.IsIntegral.of_finite A T
  have hGinj : Function.Injective g := by
    apply (RingHom.injective_iff_ker_eq_bot g.toRingHom).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R := A)
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (fun x y h =>
      hInj ((g.commutes x).symm.trans (h.trans (g.commutes y))))
  exact ⟨F, hField, inferInstance, ⟨AlgEquiv.ofBijective g ⟨hGinj, hG⟩⟩⟩

end

end EValuesFactorization
