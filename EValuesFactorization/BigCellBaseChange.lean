import EValuesFactorization.GeometricStageFactorial
import WideE.TensorLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! A prime-boundary big cell over the constants also applies when adjoining a
factor to an existing factorial coordinate ring. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

universe u

private def tensorAwayAlgebra {k R A : Type*} [Field k]
    [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] (a : A) :
    Algebra (A ⊗[k] R) (Localization.Away a ⊗[k] R) :=
  (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k A (Localization.Away a)) (AlgHom.id k R)).toRingHom.toAlgebra

private def algebraViaRingEquiv {A P T : Type*} [CommSemiring A] [CommSemiring P] [CommSemiring T]
    [Algebra A T] (f : A ≃+* P) : Algebra P T :=
  ((algebraMap A T).comp f.symm.toRingHom).toAlgebra

set_option maxHeartbeats 1000000 in
/-- A finite-type domain with a prime-boundary big cell over algebraically
closed constants remains factorial after adjoining it to a noetherian
factorial algebra over the constants. -/
theorem uniqueFactorizationMonoid_tensor_of_bigCell
    {k R A : Type u} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Algebra k R]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (boundary : Multiset A) (hp : ∀ a ∈ boundary, Prime a)
    {ι : Type*} (d : MvPolynomial ι k) (hd : d ≠ 0)
    (chart : Localization.Away boundary.prod ≃ₐ[k] Localization.Away d) :
    UniqueFactorizationMonoid (R ⊗[k] A) := by
  let C := A ⊗[k] R
  let C' := R ⊗[k] A
  let c : C ≃ₐ[k] C' := Algebra.TensorProduct.comm k A R
  letI : Algebra.FiniteType R C' := Algebra.FiniteType.baseChange (R := k) R
  letI : IsNoetherianRing C' := Algebra.FiniteType.isNoetherianRing R C'
  letI : IsNoetherianRing C := isNoetherianRing_of_ringEquiv C' c.symm.toRingEquiv
  letI : IsDomain C := tensorProduct_isDomain_of_isAlgClosed
  let j : A →+* C := algebraMap A C
  let S := Localization.Away boundary.prod ⊗[k] R
  letI : Algebra C S := tensorAwayAlgebra boundary.prod
  letI : IsLocalization.Away (j boundary.prod) S :=
    WideE.constantTensor_isLocalizationAway boundary.prod
  let P := MvPolynomial ι k
  let P' := MvPolynomial ι R
  let T := Localization.Away d ⊗[k] R
  let f : P ⊗[k] R ≃ₐ[k] P' :=
    (Algebra.TensorProduct.comm k P R).trans ((MvPolynomial.algebraTensorAlgEquiv k R).restrictScalars k)
  letI : Algebra (P ⊗[k] R) T := tensorAwayAlgebra d
  letI : IsLocalization.Away (algebraMap P (P ⊗[k] R) d) T :=
    WideE.constantTensor_isLocalizationAway d
  letI : Algebra P' T := algebraViaRingEquiv (T := T) f.toRingEquiv
  let δ : P' := f (algebraMap P (P ⊗[k] R) d)
  have hδ : δ ≠ 0 := by
    have hInjective : Function.Injective (algebraMap P (P ⊗[k] R)) :=
      Algebra.TensorProduct.includeLeft_injective (S := P) (algebraMap k R).injective
    exact fun hz => hd ((f.injective.comp hInjective) (hz.trans (by simp)))
  letI : IsLocalization.Away δ T := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv
      (S := T) (Submonoid.powers (algebraMap P (P ⊗[k] R) d)) f.toRingEquiv
    rwa [Submonoid.map_powers] at h
  have hPowers : Submonoid.powers δ ≤ P'⁰ := by
    rintro a ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hδ)
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors (S := T) P' hPowers
  have hT : UniqueFactorizationMonoid T :=
    uniqueFactorizationMonoid_of_isLocalization (S := T) (Submonoid.powers δ)
  let e : S ≃ₐ[k] T := Algebra.TensorProduct.congr chart (AlgEquiv.refl : R ≃ₐ[k] R)
  letI : IsDomain S := Function.Injective.isDomain e.toRingHom e.injective
  letI : UniqueFactorizationMonoid S := e.symm.toMulEquiv.uniqueFactorizationMonoid hT
  let primes := j '' {a | a ∈ boundary}
  have hjp (q : C) (hq : q ∈ primes) : Prime q := by
    obtain ⟨a, ha, rfl⟩ := hq
    exact prime_tensorProduct_of_field_baseChange (k := k) (A := A) (C := R)
      (fun _ _ _ => tensorProduct_isDomain_of_isAlgClosed) (hp a ha)
  have hb : j boundary.prod ∈ Submonoid.closure primes := by
    rw [map_multiset_prod]
    apply (Submonoid.closure primes).multiset_prod_mem
    rintro q hq
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
    exact Submonoid.subset_closure ⟨a, ha, rfl⟩
  have hC : UniqueFactorizationMonoid C := by
    apply uniqueFactorizationMonoid_of_localization_primeBoundary (S := S)
      (Submonoid.powers (j boundary.prod)) primes hjp
    rintro _ ⟨n, rfl⟩
    exact (Submonoid.closure primes).pow_mem hb n
  exact c.toMulEquiv.uniqueFactorizationMonoid hC

end

end EValuesFactorization
