import EValuesFactorization.GenericFiberNormalization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Extending the coefficients of a rational function field by a finite field extension. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- The tensor of a rational function field with a finite extension of its
ground field is the rational function field over the new coefficients. -/
def rationalFunctionScalarExtensionEquiv
    (k K ι : Type) [Field k] [Field K] [Algebra k K] [Module.Finite k K] :
    let P := MvPolynomial ι k
    let F := FractionRing P
    letI : Algebra K (F ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    (F ⊗[k] K) ≃ₐ[K] FractionRing (MvPolynomial ι K) := by
  let P := MvPolynomial ι k
  let F := FractionRing P
  let A := P ⊗[k] K
  let Q := MvPolynomial ι K
  let S := F ⊗[P] A
  let T := F ⊗[k] K
  letI : Algebra K A := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra A S := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K S := ((algebraMap A S).comp (algebraMap K A)).toAlgebra
  letI : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u₀ : A ≃ₐ[K] K ⊗[k] P :=
    { (Algebra.TensorProduct.comm k P K).toRingEquiv with commutes' := fun _ => rfl }
  let u : A ≃ₐ[K] Q := u₀.trans (MvPolynomial.algebraTensorAlgEquiv k K)
  letI : IsDomain A := Function.Injective.isDomain u.toRingHom u.injective
  let M := Algebra.algebraMapSubmonoid A P⁰
  letI : IsLocalization M S := baseChange_isLocalization P⁰
  have hP : Function.Injective (algebraMap P A) :=
    Algebra.TensorProduct.includeLeft_injective (S := P) (algebraMap k K).injective
  have hM : M ≤ A⁰ := by
    rintro a ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hP).mpr (nonZeroDivisors.ne_zero hb))
  letI : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors A hM
  let v : S ≃ₐ[F] T := Algebra.TensorProduct.cancelBaseChange k P F F K
  letI : Module.Finite F S := Module.Finite.of_surjective v.symm.toLinearMap v.symm.surjective
  letI : Field S := (isField_of_isIntegral_of_isField' (Field.toIsField F)).toField
  letI : IsFractionRing A S := IsLocalization.of_le (M := M) A⁰ hM fun a ha =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsLocalization.injective S hM)).mpr (nonZeroDivisors.ne_zero ha))
  have hv (a : K) : v (algebraMap K S a) = algebraMap K T a := by
    change v ((1 : F) ⊗ₜ[P] ((1 : P) ⊗ₜ[k] a)) = (1 : F) ⊗ₜ[k] a
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  let v' : S ≃ₐ[K] T := { v.toRingEquiv with commutes' := hv }
  exact v'.symm.trans (IsFractionRing.algEquivOfAlgEquiv (K := S) (L := FractionRing Q) u)

end

end EValuesFactorization
