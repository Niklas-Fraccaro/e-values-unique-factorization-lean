import EValuesFactorization.DifferentialModuleFreeness
import EValuesFactorization.EtalePrincipalOpenCover
import EValuesFactorization.LocalizedFactorial
import EValuesFactorization.NormalizationDerivations
import EValuesFactorization.PolynomialDifferentialSimplicity
import EValuesFactorization.PurityFromNormalizations
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Purity for finite normal domain covers of localizations of affine space. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
private theorem etale_of_localizations_at_maximalIdeals
    {R D : Type} [CommRing R] [CommRing D] [Algebra R D] [Algebra.FinitePresentation R D]
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      Algebra.Etale (Localization.AtPrime m) (Localization.AtPrime m ⊗[R] D)) :
    Algebra.Etale R D := by
  have hLocal (Q : PrimeSpectrum D) : Algebra.FormallyEtale R (Localization.AtPrime Q.asIdeal) := by
    let p := Q.asIdeal.under R
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p (Q.asIdeal.comap_ne_top (algebraMap R D) Q.isPrime.ne_top)
    letI : m.IsMaximal := hm
    let A := Localization.AtPrime m
    let B := A ⊗[R] D
    letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower R D B := Algebra.TensorProduct.right_isScalarTower
    letI : IsLocalization (Algebra.algebraMapSubmonoid D m.primeCompl) B :=
      baseChange_isLocalization m.primeCompl
    letI : Algebra.Etale A B := h m
    have hAvoid : Algebra.algebraMapSubmonoid D m.primeCompl ≤ Q.asIdeal.primeCompl := by
      rintro _ ⟨r, hr, rfl⟩ hQ
      exact hr (hpm hQ)
    exact formallyEtale_atPrime_of_etale_localizationChart (A := A) (B := B) m.primeCompl Q.asIdeal hAvoid
  letI : Algebra.FormallySmooth R D := Algebra.smoothLocus_eq_univ_iff.mp
    (Set.eq_univ_of_forall fun Q => (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).2)
  letI : Algebra.FormallyUnramified R D := Algebra.unramifiedLocus_eq_univ_iff.mp
    (Set.eq_univ_of_forall fun Q => (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).1)
  exact ⟨Algebra.FormallyEtale.of_unramified_and_smooth, inferInstance⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- Purity in codimension one is preserved by arbitrary localization of a
finite-dimensional polynomial algebra over a characteristic-zero field. -/
theorem heightOnePurity_of_polynomialLocalization
    {k ι R : Type} [Field k] [CharZero k] [Fintype ι] [CommRing R] [IsDomain R]
    [Algebra (MvPolynomial ι k) R] (M : Submonoid (MvPolynomial ι k)) [IsLocalization M R]
    (hM : M ≤ (MvPolynomial ι k)⁰) : HeightOnePurityForFiniteNormalDomains R := by
  let P := MvPolynomial ι k
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing M R inferInstance
  letI : UniqueFactorizationMonoid R := uniqueFactorizationMonoid_of_isLocalization M
  letI : CharZero R := charZero_of_injective_algebraMap (IsLocalization.injective R hM)
  apply heightOnePurityForFiniteNormalDomains_of_normalizations R
  intro L _ _ _
  let K := FractionRing R
  letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  letI : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral _ _
  let D := integralClosure R L
  letI : Module.Finite R D := IsIntegralClosure.finite R K L D
  letI : Algebra.FinitePresentation R D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  intro hUnram
  have hEmpty : heightOneRamificationPrimes R D = ∅ :=
    Set.eq_empty_of_forall_not_mem fun Q hQ => hQ.2 (hUnram Q hQ.1)
  apply etale_of_localizations_at_maximalIdeals
  intro m _
  let A := Localization.AtPrime m
  letI : Algebra P A := ((algebraMap R A).comp (algebraMap P R)).toAlgebra
  letI : IsScalarTower P R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra k A := ((algebraMap P A).comp (algebraMap k P)).toAlgebra
  letI : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p := m.under P
  letI : p.IsPrime := Ideal.IsPrime.comap _
  letI : IsLocalization.AtPrime A p := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M A m
  letI : IsNoetherianRing A := IsLocalization.isNoetherianRing m.primeCompl A inferInstance
  letI : UniqueFactorizationMonoid A := uniqueFactorizationMonoid_of_isLocalization m.primeCompl
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap K L (algebraMap R K r) = algebraMap K L (algebraMap A K (algebraMap R A r))
    rw [← IsScalarTower.algebraMap_apply R A K]
  let B := integralClosure A L
  let e := localizedNormalizationEquiv (D := D) (A := A) (L := L) m.primeCompl
  have hB : heightOneRamificationPrimes A B = ∅ := heightOneRamificationPrimes_eq_empty_of_equiv e
    (heightOneRamificationPrimes_eq_empty_of_localization m.primeCompl hEmpty)
  letI : Module.Finite A B := IsIntegralClosure.finite A K L B
  letI : Module.Free A B := free_of_lifts_of_derivations
    (ideal_eq_bot_or_top_of_derivations_of_polynomialLocalization (k := k) p.primeCompl)
    (exists_normalization_derivation_of_unramified_heightOne (K := K) hB)
  letI : Algebra.Etale A B := finiteStageHeightOnePurity_of_free_integralClosure (K := K) hB
  exact Algebra.Etale.of_equiv e.symm

end

end EValuesFactorization
