import EValuesFactorization.EtaleAffineScalarModel
import EValuesFactorization.EtaleIntegralClosure

/-! Removing an affine variable by comparing the two integral models at the generic point. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped TensorProduct nonZeroDivisors

local instance (priority := 100) affineVariableTensorRight
    {R S A : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A] :
    Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

private def transportScalarFiberEquiv
    {K A C D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra A D] (r : A →ₐ[K] K) :
    letI : Algebra A K := r.toRingHom.toAlgebra
    (C ≃ₐ[K] K ⊗[A] D) → (A ⊗[K] (K ⊗[A] D) ≃ₐ[A] D) → (A ⊗[K] C ≃ₐ[A] D) := by
  letI : Algebra A K := r.toRingHom.toAlgebra
  intro j e
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) j).trans e

set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The two models obtained by extension from the affine line and from its
fiber at zero agree after extending the coefficient ring to its fraction field. -/
theorem finiteEtale_affineVariable_genericFiber
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra R[X] D] [Module.Finite R[X] D] [Algebra.Etale R[X] D] :
    letI : Algebra R[X] R := (aeval (0 : R)).toRingHom.toAlgebra
    let K := FractionRing R
    let T := K ⊗[R] R[X]
    letI : Algebra R[X] T := Algebra.TensorProduct.rightAlgebra
    Nonempty (T ⊗[R[X]] (R[X] ⊗[R] (R ⊗[R[X]] D)) ≃ₐ[T] T ⊗[R[X]] D) := by
  let A := R[X]
  let K := FractionRing R
  let T := K ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  let D' := T ⊗[A] D
  letI : Algebra T D' := Algebra.TensorProduct.leftAlgebra
  let r : A →ₐ[R] R := aeval (0 : R)
  letI : Algebra A R := r.toRingHom.toAlgebra
  letI : Algebra R D := ((algebraMap A D).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := R ⊗[A] D
  let B := A ⊗[R] C
  letI : Algebra T (T ⊗[A] B) := Algebra.TensorProduct.leftAlgebra
  let ρ := tensorAugmentation (L := K) r
  letI : Algebra T K := ρ.toRingHom.toAlgebra
  let eT : T ≃ₐ[K] K[X] :=
    polynomialTensorRightEquiv.trans (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid R K K))
  obtain ⟨_, _, ⟨e⟩⟩ := finiteEtale_scalarModel_of_equivAffineLine (D := D') eT ρ
  let u : T ⊗[A] B ≃ₐ[T] T ⊗[K] (K ⊗[R] C) := tensorBaseChangeScalarEquiv (A := A) (L := K) C
  let v : T ⊗[K] (K ⊗[R] C) ≃ₐ[T] D' :=
    transportScalarFiberEquiv (A := T) (D := D') ρ (tensorBaseChangeFiberEquiv r).symm e
  exact ⟨u.trans v⟩

set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If both models are integrally closed in their generic fibers, the generic
comparison identifies the original algebra with the extension of its fiber. -/
theorem finiteEtale_affineVariable_scalarModel_of_normalGenericFiber
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra R[X] D] [Module.Finite R[X] D] [Algebra.Etale R[X] D] :
    let A := R[X]
    letI : Algebra A R := (aeval (0 : R)).toRingHom.toAlgebra
    let T := FractionRing R ⊗[R] A
    letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
    let B := A ⊗[R] (R ⊗[A] D)
    letI : CommRing B := Algebra.TensorProduct.instCommRing
    letI : Algebra A B := Algebra.TensorProduct.leftAlgebra
    letI : Algebra B (T ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra D (T ⊗[A] D) := Algebra.TensorProduct.rightAlgebra
    IsIntegralClosure B A (T ⊗[A] B) → IsIntegralClosure D A (T ⊗[A] D) →
      Nonempty (B ≃ₐ[A] D) := by
  let A := R[X]
  letI : Algebra A R := (aeval (0 : R)).toRingHom.toAlgebra
  let T := FractionRing R ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  let B := A ⊗[R] (R ⊗[A] D)
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra A B := Algebra.TensorProduct.leftAlgebra
  letI : Algebra B (T ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra D (T ⊗[A] D) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra T (T ⊗[A] B) := Algebra.TensorProduct.leftAlgebra
  letI : Algebra T (T ⊗[A] D) := Algebra.TensorProduct.leftAlgebra
  letI : IsScalarTower A T (T ⊗[A] B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A T (T ⊗[A] D) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A B (T ⊗[A] B) := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower A D (T ⊗[A] D) := Algebra.TensorProduct.right_isScalarTower
  change IsIntegralClosure B A (T ⊗[A] B) → IsIntegralClosure D A (T ⊗[A] D) → Nonempty (B ≃ₐ[A] D)
  intro hB hD
  letI := hB
  letI := hD
  have he : Nonempty (T ⊗[A] B ≃ₐ[T] T ⊗[A] D) := finiteEtale_affineVariable_genericFiber (R := R) D
  obtain ⟨e⟩ := he
  let eA : T ⊗[A] B ≃ₐ[A] T ⊗[A] D := e.restrictScalars A
  exact ⟨normalizationEquivOfGenericFiber (R := A) (B := B) (D := D) (C := T ⊗[A] B) (S := T ⊗[A] D) eA⟩

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- The affine variable can be removed when the two finite models are normal
and the nonzero coefficients act by non-zero-divisors on both. -/
theorem finiteEtale_affineVariable_scalarModel_of_integrallyClosed
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra R[X] D] [Module.Finite R[X] D] [Algebra.Etale R[X] D]
    [IsIntegrallyClosed D] :
    let A := R[X]
    letI : Algebra A R := (aeval (0 : R)).toRingHom.toAlgebra
    let B := A ⊗[R] (R ⊗[A] D)
    let M := Algebra.algebraMapSubmonoid A R⁰
    ∀ [IsIntegrallyClosed B],
      Algebra.algebraMapSubmonoid B M ≤ B⁰ →
      Algebra.algebraMapSubmonoid D M ≤ D⁰ →
      Nonempty (B ≃ₐ[A] D) := by
  let A := R[X]
  letI : Algebra A R := (aeval (0 : R)).toRingHom.toAlgebra
  let B := A ⊗[R] (R ⊗[A] D)
  let M := Algebra.algebraMapSubmonoid A R⁰
  change ∀ [IsIntegrallyClosed B], Algebra.algebraMapSubmonoid B M ≤ B⁰ →
    Algebra.algebraMapSubmonoid D M ≤ D⁰ → Nonempty (B ≃ₐ[A] D)
  intro hNormal hB hD
  letI : IsIntegrallyClosed B := hNormal
  let T := FractionRing R ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra A B := Algebra.TensorProduct.leftAlgebra
  letI : IsLocalization M T := baseChange_isLocalization (B := A) (T := FractionRing R) R⁰
  letI : Algebra B (T ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra D (T ⊗[A] D) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A B (T ⊗[A] B) := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower A D (T ⊗[A] D) := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (Algebra.algebraMapSubmonoid B M) (T ⊗[A] B) := baseChange_isLocalization M
  letI : IsLocalization (Algebra.algebraMapSubmonoid D M) (T ⊗[A] D) := baseChange_isLocalization M
  letI : IsIntegrallyClosedIn B (T ⊗[A] B) := isIntegrallyClosedIn_of_localization_nonZeroDivisors _ hB
  letI : IsIntegrallyClosedIn D (T ⊗[A] D) := isIntegrallyClosedIn_of_localization_nonZeroDivisors _ hD
  letI : Module.Finite R (R ⊗[A] D) := inferInstance
  letI : Module.Finite A B := inferInstance
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  letI : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
  exact finiteEtale_affineVariable_scalarModel_of_normalGenericFiber (R := R) D
    IsIntegralClosure.of_isIntegrallyClosedIn IsIntegralClosure.of_isIntegrallyClosedIn

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Over a normal noetherian polynomial base, the finite étale algebra comes
from its fiber at zero. -/
theorem finiteEtale_affineVariable_scalarModel
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R[X]]
    [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra R[X] D] [Module.Finite R[X] D] [Algebra.Etale R[X] D] :
    letI : Algebra R[X] R := (aeval (0 : R)).toRingHom.toAlgebra
    Nonempty (R[X] ⊗[R] (R ⊗[R[X]] D) ≃ₐ[R[X]] D) := by
  let A := R[X]
  letI : Algebra A R := (aeval (0 : R)).toRingHom.toAlgebra
  let B := A ⊗[R] (R ⊗[A] D)
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra A B := Algebra.TensorProduct.leftAlgebra
  letI : Module.Finite A B := inferInstanceAs (Module.Finite A (A ⊗[R] (R ⊗[A] D)))
  letI : Algebra.Etale A B := inferInstanceAs (Algebra.Etale A (A ⊗[R] (R ⊗[A] D)))
  let M := Algebra.algebraMapSubmonoid A R⁰
  let T := FractionRing R ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization M T := baseChange_isLocalization (B := A) (T := FractionRing R) R⁰
  have hM : M ≤ A⁰ := by
    rintro a ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap R A) Polynomial.C_injective).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  exact finiteEtale_affineVariable_scalarModel_of_normalGenericFiber (R := R) D
    (finiteEtale_isIntegralClosure_of_localization M hM)
    (finiteEtale_isIntegralClosure_of_localization M hM)

end

end EValuesFactorization
