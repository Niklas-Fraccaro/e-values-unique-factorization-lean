import EValuesFactorization.CurveNormalizationModel
import EValuesFactorization.PolynomialGaussRamification
import EValuesFactorization.RamificationResidueField
import EValuesFactorization.TensorNormalizationEtaleCriterion
import EValuesFactorization.NormalizationGoingDown

/-! Unramifiedness at Gauss primes detects ramification in the coefficients. -/

namespace EValuesFactorization

noncomputable section

open Polynomial

set_option maxHeartbeats 850000 in
/-- In a finite extension of normal noetherian ℚ-algebras, the Gauss
extensions of a height-one prime pair are unramified exactly when the
original pair is unramified. -/
theorem isUnramifiedAt_polynomialMap_C_iff
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
    [Algebra ℚ R] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hp : p.height = 1) (hq : q.height = 1) :
    letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
    letI : (q.map (C : S →+* S[X])).IsPrime := Ideal.isPrime_map_C_of_isPrime inferInstance
    Algebra.IsUnramifiedAt R[X] (q.map (C : S →+* S[X])) ↔ Algebra.IsUnramifiedAt R q := by
  let P := p.map (C : R →+* R[X])
  let Q := q.map (C : S →+* S[X])
  let f := Polynomial.mapRingHom (algebraMap R S)
  letI : Algebra R[X] S[X] := f.toAlgebra
  letI : P.IsPrime := Ideal.isPrime_map_C_of_isPrime inferInstance
  letI : Q.IsPrime := Ideal.isPrime_map_C_of_isPrime inferInstance
  letI : Q.LiesOver P := ⟨by
    change p.map (C : R →+* R[X]) = Q.comap f
    exact (congrArg (Ideal.map (C : R →+* R[X]))
      (show p = q.comap (algebraMap R S) from Ideal.LiesOver.over)).trans
      (gaussIdeal_comap (algebraMap R S) q)⟩
  have hp₀ : p ≠ ⊥ := by
    rintro rfl
    rw [Ideal.height_eq_primeHeight] at hp
    change Order.height (⊥ : PrimeSpectrum R) = 1 at hp
    simp at hp
  have hq₀ : q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.height_eq_primeHeight] at hq
    change Order.height (⊥ : PrimeSpectrum S) = 1 at hq
    simp at hq
  letI : IsDiscreteValuationRing (Localization.AtPrime p) := isDVR_at_height_one p hp
  letI : IsDiscreteValuationRing (Localization.AtPrime q) := isDVR_at_height_one q hq
  letI : IsDiscreteValuationRing (Localization.AtPrime P) := isDVR_at_gaussPrime p hp₀
  letI : IsDiscreteValuationRing (Localization.AtPrime Q) := isDVR_at_gaussPrime q hq₀
  let e := polynomialCoefficientBaseChangeEquiv (R := R) (S := S)
  letI : Module.Finite R[X] S[X] := Module.Finite.of_surjective e.toLinearMap e.surjective
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  letI : Algebra.IsIntegral R[X] S[X] := Algebra.IsIntegral.of_finite R[X] S[X]
  letI : CharZero p.ResidueField :=
    charZero_of_injective_ringHom ((algebraMap R p.ResidueField).comp (algebraMap ℚ R)).injective
  letI : CharZero P.ResidueField := charZero_of_injective_ringHom
    (((algebraMap R[X] P.ResidueField).comp (C : R →+* R[X])).comp (algebraMap ℚ R)).injective
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p)
  have hπG := irreducible_gaussLocalRingHom p hπ
  have hGauss := isUnramifiedAt_iff_addVal_uniformizer_of_integral
    (Polynomial.map_injective (algebraMap R S) hinj) P Q hπG
  have hCoeff := isUnramifiedAt_iff_addVal_uniformizer_of_integral hinj p q hπ
  refine hGauss.trans ?_
  let hPQ : P = Q.comap f := Ideal.LiesOver.over
  let hpq : p = q.comap (algebraMap R S) := Ideal.LiesOver.over
  let j := Localization.localRingHom p q (algebraMap R S) hpq
  let jG := Localization.localRingHom P Q f hPQ
  have hComm : jG (gaussLocalRingHom p π) = gaussLocalRingHom q (j π) :=
    DFunLike.congr_fun (gaussLocalRingHom_comp_localRingHom (algebraMap R S) p q hpq hPQ) π
  change IsDiscreteValuationRing.addVal (Localization.AtPrime Q) (jG (gaussLocalRingHom p π)) = 1 ↔
    Algebra.IsUnramifiedAt R q
  rw [hComm, addVal_gaussLocalRingHom q]
  exact hCoeff.symm

set_option maxHeartbeats 1050000 in
/-- Once a finite cover of an affine line comes from a finite normal
coefficient model, purity for the coefficient ring suffices. -/
theorem etale_polynomial_of_heightOneUnramified_of_purity_coefficients
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
    [Algebra ℚ R] [Algebra R S] [Module.Finite R S] [Algebra.HasGoingDown R S]
    (hInj : Function.Injective (algebraMap R S)) (hPurity : HeightOnePurityForFiniteNormalDomains R) :
    letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
    heightOneRamificationPrimes R[X] S[X] = ∅ → Algebra.Etale R[X] S[X] := by
  letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  intro hUnram
  have hCoeff : heightOneRamificationPrimes R S = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro q hq
    let p := q.asIdeal.under R
    letI : p.IsPrime := Ideal.IsPrime.comap _
    letI : q.asIdeal.LiesOver p := ⟨rfl⟩
    have hp : p.height = 1 := (height_eq_of_integral_hasGoingDown q.asIdeal).symm.trans hq.1
    let Q := q.asIdeal.map (C : S →+* S[X])
    letI : Q.IsPrime := Ideal.isPrime_map_C_of_isPrime inferInstance
    have hQ : Q.height = 1 := height_map_polynomial_C_eq_one q.asIdeal hq.1
    have hUn : Algebra.IsUnramifiedAt R[X] Q := by
      by_contra hn
      have h : (⟨Q, inferInstance⟩ : PrimeSpectrum S[X]) ∈ heightOneRamificationPrimes R[X] S[X] :=
        ⟨hQ, hn⟩
      rwa [hUnram] at h
    exact hq.2 ((isUnramifiedAt_polynomialMap_C_iff hInj p q.asIdeal hp hq.1).mp hUn)
  letI : Algebra.Etale R S := hPurity S hInj hCoeff
  exact Algebra.Etale.of_equiv (polynomialCoefficientBaseChangeEquiv (R := R) (S := S))

end

end EValuesFactorization
