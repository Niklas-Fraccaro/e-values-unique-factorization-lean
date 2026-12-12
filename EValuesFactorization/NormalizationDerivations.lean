import EValuesFactorization.DerivationEtaleExtension
import EValuesFactorization.LocalizationRamification
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Derivations of a factorial base preserve integral elements in an extension
that is unramified in codimension one. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors TensorProduct

private def heightOneLocalizationAlgebra {R K : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] :
    Algebra (Localization.AtPrime p) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ p.primeCompl R⁰ p.primeCompl_le_nonZeroDivisors

private theorem heightOneLocalization_isScalarTower {R K : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) K := heightOneLocalizationAlgebra p
    IsScalarTower R (Localization.AtPrime p) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ p.primeCompl R⁰ p.primeCompl_le_nonZeroDivisors

private theorem mem_fractionRange_of_heightOne
    {R K : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] (z : K)
    (h : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      letI : Algebra (Localization.AtPrime p) K := heightOneLocalizationAlgebra p
      z ∈ Set.range (algebraMap (Localization.AtPrime p) K)) :
    z ∈ Set.range (algebraMap R K) := by
  classical
  obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd a (b : R)
  have hg : gcd a (b : R) ≠ 0 := by
    intro hg
    simp [hg] at hv
  have hv0 : v ≠ 0 := by
    intro hv0
    simp [hv0] at hv
  by_cases hvUnit : IsUnit v
  · obtain ⟨w, hw⟩ : (b : R) ∣ a := calc
      (b : R) = gcd a (b : R) * v := hv
      _ ∣ gcd a (b : R) * u := mul_dvd_mul_left _ hvUnit.dvd
      _ = a := hu.symm
    exact ⟨w, IsLocalization.eq_mk'_of_mul_eq (mul_comm w (b : R) |>.trans hw.symm)⟩
  exfalso
  obtain ⟨t, ht, htv⟩ := WfDvdMonoid.exists_irreducible_factor hvUnit hv0
  have hPrime := UniqueFactorizationMonoid.irreducible_iff_prime.mp ht
  let p : Ideal R := Ideal.span {t}
  letI : p.IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr hPrime
  let A := Localization.AtPrime p
  letI : Algebra A K := heightOneLocalizationAlgebra p
  letI : IsScalarTower R A K := heightOneLocalization_isScalarTower p
  letI : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A K
  let f := algebraMap R A
  obtain ⟨x, hx⟩ := h p (height_span_singleton_of_prime hPrime)
  have hrel : f (b : R) * x = f a := by
    apply (IsFractionRing.injective A K)
    rw [map_mul, ← IsScalarTower.algebraMap_apply R A K,
      ← IsScalarTower.algebraMap_apply R A K, hx, mul_comm]
    exact IsLocalization.mk'_spec K a b
  have hfg : f (gcd a (b : R)) ≠ 0 :=
    (map_ne_zero_iff f (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)).mpr hg
  have hdiv : f v ∣ f u := by
    refine ⟨x, mul_left_cancel₀ hfg ?_⟩
    rw [← map_mul, ← mul_assoc, ← map_mul, ← hv, ← hu, hrel]
  have hvp : v ∈ p := Ideal.mem_span_singleton.mpr htv
  have hup : u ∉ p := fun hp => ht.not_isUnit
    (isUnit_of_dvd_unit (dvd_gcd (Ideal.mem_span_singleton.mp hp) htv) huv)
  let unit_iff := IsLocalization.AtPrime.isUnit_to_map_iff A p
  exact (unit_iff v).mp (isUnit_of_dvd_unit hdiv ((unit_iff u).mpr hup)) hvp

set_option maxHeartbeats 1500000 in
private theorem isIntegral_of_heightOne
    {R K L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [FiniteDimensional K L] (z : L)
    (h : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      let A := Localization.AtPrime p
      letI : Algebra A K := heightOneLocalizationAlgebra p
      letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
      IsIntegral A z) : IsIntegral R z := by
  let P := minpoly K z
  have hP : P ∈ Polynomial.lifts (algebraMap R K) := (Polynomial.lifts_iff_coeff_lifts P).mpr fun i => by
    apply mem_fractionRange_of_heightOne
    intro p _ hp
    let A := Localization.AtPrime p
    letI : Algebra A K := heightOneLocalizationAlgebra p
    letI : IsScalarTower R A K := heightOneLocalization_isScalarTower p
    letI : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A K
    letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
    letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsDiscreteValuationRing A := isDVR_at_height_one p hp
    have he : (minpoly A z).map (algebraMap A K) = P :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' (K := K) (h p hp)).symm
    refine ⟨(minpoly A z).coeff i, ?_⟩
    rw [← Polynomial.coeff_map, he]
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts P).mp hP
  have hMonic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  refine ⟨q, (IsFractionRing.injective R K).monic_map_iff.mpr (hq ▸ hMonic), ?_⟩
  have hRoot : Polynomial.aeval z P = 0 := minpoly.aeval K z
  rwa [← hq, Polynomial.aeval_map_algebraMap] at hRoot

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Derivations of a characteristic-zero factorial base lift to its finite
normalization if the normalization is unramified in codimension one. -/
theorem exists_normalization_derivation_of_unramified_heightOne
    {k R K L : Type} [CommRing k] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [Algebra k R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (h : heightOneRamificationPrimes R (integralClosure R L) = ∅)
    (δ : Derivation k R R) : ∃ D : integralClosure R L →+ integralClosure R L,
      ∀ r x, D (r • x) = δ r • x + r • D x := by
  let B := integralClosure R L
  letI : Module.Finite R B := IsIntegralClosure.finite R K L B
  letI : Algebra k L := ((algebraMap R L).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization R⁰
  letI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  letI : Algebra.FormallyEtale R L := Algebra.FormallyEtale.comp R K L
  let δ₀ : Derivation k R L := (Algebra.linearMap R L).compDer δ
  let Δ : Derivation k L L := extendDerivationOfFormallyEtale (S := L) δ₀
  have hStable (x : B) : IsIntegral R (Δ x.val) := by
    apply isIntegral_of_heightOne (K := K)
    intro p _ hp
    let A := Localization.AtPrime p
    letI : Algebra A K := heightOneLocalizationAlgebra p
    letI : IsScalarTower R A K := heightOneLocalization_isScalarTower p
    letI : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A K
    letI : IsDiscreteValuationRing A := isDVR_at_height_one p hp
    letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
    letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R L r = algebraMap K L (algebraMap A K (algebraMap R A r))
      rw [← IsScalarTower.algebraMap_apply R A K, IsScalarTower.algebraMap_apply R K L]
    let N := integralClosure A L
    let e := localizedNormalizationEquiv (D := B) (A := A) (L := L) p.primeCompl
    letI : Algebra.Etale A (A ⊗[R] B) := finiteEtale_localizedNormalization_of_pid (K := K) p.primeCompl h
    letI : Algebra.Etale A N := Algebra.Etale.of_equiv e
    letI : Algebra R N := ((algebraMap A N).comp (algebraMap R A)).toAlgebra
    letI : IsScalarTower R A N := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_isLocalization p.primeCompl
    letI : Algebra.FormallyEtale R N := Algebra.FormallyEtale.comp R A N
    letI : Algebra k N := ((algebraMap R N).comp (algebraMap k R)).toAlgebra
    letI : IsScalarTower k R N := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower R N L := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R L r = algebraMap N L (algebraMap A N (algebraMap R A r))
      rw [← IsScalarTower.algebraMap_apply A N L, ← IsScalarTower.algebraMap_apply R A L]
    letI : IsScalarTower k N L := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R L (algebraMap k R r) = algebraMap N L (algebraMap R N (algebraMap k R r))
      exact IsScalarTower.algebraMap_apply R N L _
    let δₙ : Derivation k R N := (Algebra.linearMap R N).compDer δ
    let Δₙ : Derivation k N N := extendDerivationOfFormallyEtale (S := N) δₙ
    have he : Δ.compAlgebraMap N = (Algebra.linearMap N L).compDer Δₙ := by
      apply derivation_eq_of_formallyEtale (R := R)
      intro r
      change Δ (algebraMap N L (algebraMap R N r)) = algebraMap N L (Δₙ (algebraMap R N r))
      rw [← IsScalarTower.algebraMap_apply R N L, extendDerivationOfFormallyEtale_algebraMap]
      change algebraMap R L (δ r) = algebraMap N L (extendDerivationOfFormallyEtale δₙ (algebraMap R N r))
      rw [extendDerivationOfFormallyEtale_algebraMap]
      exact IsScalarTower.algebraMap_apply R N L _
    let y : N := ⟨x.val, x.property.tower_top⟩
    have hy := Derivation.congr_fun he y
    change Δ x.val = (Δₙ y).val at hy
    exact hy.symm ▸ (Δₙ y).property
  let lift : B →+ B :=
    { toFun := fun x => ⟨Δ x.val, hStable x⟩
      map_zero' := Subtype.ext (map_zero Δ)
      map_add' := fun a b => Subtype.ext (map_add Δ a.val b.val) }
  refine ⟨lift, fun r x => Subtype.ext ?_⟩
  change Δ ((r • x : B).val) = (δ r • x : B).val + (r • lift x : B).val
  simp only [Subalgebra.coe_smul, Algebra.smul_def]
  change Δ (algebraMap R L r * x.val) = algebraMap R L (δ r) * x.val + algebraMap R L r * Δ x.val
  rw [Δ.leibniz, extendDerivationOfFormallyEtale_algebraMap]
  have hδ₀ : δ₀ r = algebraMap R L (δ r) := rfl
  rw [hδ₀]
  simp only [smul_eq_mul, add_comm, mul_comm]

end

end EValuesFactorization
