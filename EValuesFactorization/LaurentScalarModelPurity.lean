import EValuesFactorization.LaurentLineScalarPurity
import EValuesFactorization.FiniteNormalDomainFractionModel
import Mathlib.RingTheory.Flat.Localization

/-! Purity for Laurent algebras with a scalar model at the generic point. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A finite normal Laurent domain with a scalar model after inverting
the nonzero coefficients is étale under purity in the coefficients and
absence of ramification at height-one primes. -/
theorem etale_laurent_of_genericScalarModel_of_purity_coefficients
    {R D : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra (LaurentPolynomial R) D] [Module.Finite (LaurentPolynomial R) D]
    (hPurity : HeightOnePurityForFiniteNormalDomains R)
    (hInj : Function.Injective (algebraMap (LaurentPolynomial R) D))
    (hUnram : heightOneRamificationPrimes (LaurentPolynomial R) D = ∅)
    {C : Type} [CommRing C] [Algebra (FractionRing R) C] [Module.Finite (FractionRing R) C]
    (hModel :
      let K := FractionRing R
      let A := LaurentPolynomial R
      let P := LaurentPolynomial K
      letI : Algebra A P := WideE.laurentCoefficientAlgebra R K
      Nonempty ((P ⊗[K] C) ≃ₐ[P] (P ⊗[A] D))) :
    Algebra.Etale (LaurentPolynomial R) D := by
  let K := FractionRing R
  let A := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra A P := WideE.laurentCoefficientAlgebra R K
  let M := Algebra.algebraMapSubmonoid A R⁰
  let N := Algebra.algebraMapSubmonoid D M
  let T := P ⊗[A] D
  letI : Algebra D T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A D T := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization M P := laurentCoefficient_isLocalization
  letI : IsLocalization N T := baseChange_isLocalization M
  have hCoeff : Function.Injective (algebraMap R A) := Finsupp.single_injective (0 : ℤ)
  have hM : M ≤ A⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hCoeff).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  have hN : N ≤ D⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hInj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (hM ha)))
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors (S := T) D hN
  letI : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization T N hN
  letI : Module.Flat A P := IsLocalization.flat P M
  have hP : Function.Injective (algebraMap P T) :=
    Algebra.TensorProduct.includeLeft_injective (S := P) hInj
  let F := FractionRing P
  let L := FractionRing T
  let g : P →+* L := (algebraMap T L).comp (algebraMap P T)
  have hg : Function.Injective g := (IsFractionRing.injective T L).comp hP
  let f : F →+* L := IsFractionRing.lift hg
  letI : Algebra F L := f.toAlgebra
  letI : Algebra P L := ((algebraMap F L).comp (algebraMap P F)).toAlgebra
  letI : IsScalarTower P F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower P T L := IsScalarTower.of_algebraMap_eq (R := P) (S := T) (A := L) fun a => by
    change f (algebraMap P F a) = g a
    exact IsFractionRing.lift_algebraMap hg a
  letI : Algebra K L := ((algebraMap P L).comp (algebraMap K P)).toAlgebra
  letI : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite P T := inferInstance
  letI : Module.Finite F L := finite_fractionField_of_finite_normal_domain (R := P) (D := T)
  letI : Algebra.IsIntegral P T := Algebra.IsIntegral.of_finite P T
  letI : IsIntegralClosure T P L := IsIntegralClosure.of_isIntegrallyClosed T P L
  let eT := IsIntegralClosure.equiv P T L (integralClosure P L)
  letI : IsFractionRing (integralClosure P L) L := integralClosure.isFractionRing_of_finite_extension F L
  obtain ⟨e⟩ := hModel
  obtain ⟨C', hFinite, hTop⟩ := exists_scalarCompositum_of_scalarNormalization (F := F) (e.trans eT)
  letI : FiniteDimensional K C' := hFinite
  letI : Algebra A L := ((algebraMap P L).comp (algebraMap A P)).toAlgebra
  letI : Algebra D L := ((algebraMap T L).comp (algebraMap D T)).toAlgebra
  letI : IsScalarTower D T L := IsScalarTower.of_algebraMap_eq (R := D) (S := T) (A := L) fun _ => rfl
  letI : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap P L (algebraMap A P a) =
      algebraMap T L (algebraMap D T (algebraMap A D a))
    rw [IsScalarTower.algebraMap_apply P T L,
      ← IsScalarTower.algebraMap_apply A P T, IsScalarTower.algebraMap_apply A D T]
  letI : IsFractionRing D L := isFractionRing_of_localization_fractionRing (S := T) N hN
  letI : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
  letI : IsIntegralClosure D A L := IsIntegralClosure.of_isIntegrallyClosed D A L
  let eD := IsIntegralClosure.equiv A D L (integralClosure A L)
  letI : Algebra.Etale A (integralClosure A L) :=
    finiteEtale_laurentLineNormalization_of_scalarCompositum_of_purity_coefficients
      hPurity C' hTop (heightOneRamificationPrimes_eq_empty_of_equiv eD hUnram)
  exact Algebra.Etale.of_equiv eD.symm

end

end EValuesFactorization
