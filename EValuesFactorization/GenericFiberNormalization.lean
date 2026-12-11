import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.TensorProduct.Basic

/-! Extending generic-fiber isomorphisms to their integral models. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

/-- Tensoring with a localization inverts the image of its denominators. -/
theorem baseChange_isLocalization
    {R B T : Type*} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]
    (M : Submonoid R) [IsLocalization M T] :
    letI : Algebra B (T ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid B M) (T ⊗[R] B) := by
  letI : Algebra B (T ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R B (T ⊗[R] B) := Algebra.TensorProduct.right_isScalarTower
  let f := (IsScalarTower.toAlgHom R B (T ⊗[R] B)).toLinearMap
  exact (isLocalizedModule_iff_isLocalization (S := M)).mp
    ((isLocalizedModule_iff_isBaseChange M T f).mpr (TensorProduct.isBaseChange R B T))

/-- An integrally closed ring stays integrally closed inside any localization
at non-zero-divisors. -/
theorem isIntegrallyClosedIn_of_localization_nonZeroDivisors
    {A B : Type*} [CommRing A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (hM : M ≤ A⁰) : IsIntegrallyClosedIn A B := by
  let F := FractionRing A
  have hu (s : M) : IsUnit (algebraMap A F s) :=
    IsLocalization.map_units (M := A⁰) F ⟨(s : A), hM s.property⟩
  let f : B →ₐ[A] F := { IsLocalization.lift hu with commutes' := IsLocalization.lift_eq hu }
  have hB := IsLocalization.injective B hM
  have hf : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq M f.toRingHom).mpr
    intro x y
    change algebraMap A B x = algebraMap A B y ↔ f (algebraMap A B x) = f (algebraMap A B y)
    rw [f.commutes, f.commutes, hB.eq_iff, (IsFractionRing.injective A F).eq_iff]
  exact f.isIntegrallyClosedIn hf inferInstance

variable {R B C D S : Type*} [CommRing R] [CommRing B] [CommRing C] [CommRing D] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R D] [Algebra R S] [Algebra B C] [Algebra D S]
  [IsScalarTower R B C] [IsScalarTower R D S] [IsIntegralClosure B R C] [IsIntegralClosure D R S]
  (e : C ≃ₐ[R] S)

private theorem isIntegralClosure_of_genericFiber :
    letI : Algebra B S := (e.toAlgHom.comp (IsScalarTower.toAlgHom R B C)).toRingHom.toAlgebra
    IsIntegralClosure B R S := by
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom R B C)
  letI : Algebra B S := j.toRingHom.toAlgebra
  refine ⟨e.injective.comp (IsIntegralClosure.algebraMap_injective B R C), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp
      (hx.map e.symm.toAlgHom : IsIntegral R (e.symm x))
    exact ⟨b, (congrArg e hb).trans (e.apply_symm_apply x)⟩
  · rintro ⟨b, rfl⟩
    have hb : IsIntegral R (algebraMap B C b) := IsIntegralClosure.isIntegral_iff.mpr ⟨b, rfl⟩
    exact hb.map e.toAlgHom

/-- An isomorphism of generic fibers identifies their integral models over the base. -/
def normalizationEquivOfGenericFiber : B ≃ₐ[R] D := by
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom R B C)
  letI : Algebra B S := j.toRingHom.toAlgebra
  letI : IsScalarTower R B S := IsScalarTower.of_algHom j
  letI : IsIntegralClosure B R S := isIntegralClosure_of_genericFiber e
  exact IsIntegralClosure.equiv R B S D

/-- The extended isomorphism uses the given embedding in the generic fibers. -/
theorem normalizationEquivOfGenericFiber_apply (b : B) :
    algebraMap D S (normalizationEquivOfGenericFiber e b) = e (algebraMap B C b) := by
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom R B C)
  letI : Algebra B S := j.toRingHom.toAlgebra
  letI : IsScalarTower R B S := IsScalarTower.of_algHom j
  letI : IsIntegralClosure B R S := isIntegralClosure_of_genericFiber e
  change algebraMap D S (IsIntegralClosure.equiv R B S D b) = _
  exact IsIntegralClosure.algebraMap_equiv R B S D b

end

end EValuesFactorization
