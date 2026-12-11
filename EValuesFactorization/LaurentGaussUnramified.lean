import EValuesFactorization.PolynomialGaussUnramified
import EValuesFactorization.LocalizationRamification

/-! Coefficient ramification detected on the Laurent line. -/

namespace EValuesFactorization

noncomputable section

open Polynomial WideE

set_option maxHeartbeats 1500000 in
/-- At every height-one coefficient prime pair, the corresponding Gauss
prime survives inversion of the variable. Thus unramifiedness on the
Laurent line forces unramifiedness at the coefficient prime. -/
theorem isUnramifiedAt_of_heightOneUnramified_laurentPolynomial
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
    [Algebra ℚ R] [Algebra R S] [Module.Finite R S]
    (hInj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hp : p.height = 1) (hq : q.height = 1) :
    letI : Algebra (LaurentPolynomial R) (LaurentPolynomial S) := laurentCoefficientAlgebra R S
    heightOneRamificationPrimes (LaurentPolynomial R) (LaurentPolynomial S) = ∅ →
      Algebra.IsUnramifiedAt R q := by
  classical
  let A := LaurentPolynomial R
  let B := LaurentPolynomial S
  letI : Algebra A B := laurentCoefficientAlgebra R S
  let f := Polynomial.mapRingHom (algebraMap R S)
  letI : Algebra R[X] S[X] := f.toAlgebra
  letI : Algebra R[X] B := ((algebraMap S[X] B).comp f).toAlgebra
  letI : IsScalarTower R[X] S[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hMap : (algebraMap A B).comp (algebraMap R[X] A) = algebraMap R[X] B := by
    apply Polynomial.ringHom_ext
    · intro a
      change mapLaurentCoefficients (algebraMap R S) ((Polynomial.C a).toLaurent) =
        ((Polynomial.C a).map (algebraMap R S)).toLaurent
      rw [Polynomial.toLaurent_C, mapLaurentCoefficients_C, Polynomial.map_C, Polynomial.toLaurent_C]
    · change mapLaurentCoefficients (algebraMap R S) (X : R[X]).toLaurent =
        ((X : R[X]).map (algebraMap R S)).toLaurent
      rw [Polynomial.map_X, Polynomial.toLaurent_X, mapLaurentCoefficients_T, Polynomial.toLaurent_X]
  letI : IsScalarTower R[X] A B :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun hMap a).symm
  let M := Submonoid.powers (X : R[X])
  let M' := Submonoid.powers (X : S[X])
  letI : IsLocalization (Algebra.algebraMapSubmonoid S[X] M) B := by
    change IsLocalization (M.map f) B
    rw [Submonoid.map_powers, show f (X : R[X]) = (X : S[X]) from Polynomial.map_X _]
    exact LaurentPolynomial.isLocalization
  intro h
  let q₀ := q.map (Polynomial.C : S →+* S[X])
  letI : q₀.IsPrime := Ideal.isPrime_map_C_of_isPrime inferInstance
  have hDisjoint : Disjoint (M' : Set S[X]) (q₀ : Set S[X]) := by
    apply (Ideal.disjoint_powers_iff_not_mem _ (inferInstance : q₀.IsPrime).isRadical).mpr
    intro hX
    exact (inferInstance : q.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem q
      (by simpa only [Polynomial.coeff_X_one] using (Ideal.mem_map_C_iff.mp hX) 1) isUnit_one)
  let e := IsLocalization.orderIsoOfPrime M' B
  let Q := e.symm ⟨q₀, inferInstance, hDisjoint⟩
  letI : Q.val.IsPrime := Q.property
  have hContract : Q.val.under S[X] = q₀ :=
    congrArg Subtype.val (e.apply_symm_apply ⟨q₀, inferInstance, hDisjoint⟩)
  have hHeight : Q.val.height = 1 := by
    rw [← IsLocalization.height_comap M' Q.val]
    change (Q.val.under S[X]).height = 1
    rw [hContract]
    exact height_map_polynomial_C_eq_one q hq
  have hUn : Algebra.IsUnramifiedAt A Q.val := by
    by_contra hn
    have hQ : (⟨Q.val, Q.property⟩ : PrimeSpectrum B) ∈ heightOneRamificationPrimes A B :=
      ⟨hHeight, hn⟩
    rwa [h] at hQ
  let Q₁ : PrimeSpectrum S[X] := ⟨Q.val.under S[X], Ideal.IsPrime.comap _⟩
  have hPoly₁ : Algebra.IsUnramifiedAt R[X] Q₁.asIdeal :=
    (isUnramifiedAt_localizationSquare_iff (R := R[X]) (D := S[X]) (A := A) M Q.val).mp hUn
  have hEq : Q₁ = (⟨q₀, inferInstance⟩ : PrimeSpectrum S[X]) := PrimeSpectrum.ext hContract
  have hPoly : Algebra.IsUnramifiedAt R[X] q₀ :=
    Eq.mp (congrArg (fun Q' : PrimeSpectrum S[X] => Algebra.IsUnramifiedAt R[X] Q'.asIdeal) hEq) hPoly₁
  exact (isUnramifiedAt_polynomialMap_C_iff hInj p q hp hq).mp hPoly

set_option maxHeartbeats 1000000 in
/-- A finite Laurent cover given by a normal coefficient model is étale
if it is unramified in height one and purity holds in the coefficients. -/
theorem etale_laurentPolynomial_of_heightOneUnramified_of_purity_coefficients
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
    [Algebra ℚ R] [Algebra R S] [Module.Finite R S] [Algebra.HasGoingDown R S]
    (hInj : Function.Injective (algebraMap R S)) (hPurity : HeightOnePurityForFiniteNormalDomains R) :
    letI : Algebra (LaurentPolynomial R) (LaurentPolynomial S) := laurentCoefficientAlgebra R S
    heightOneRamificationPrimes (LaurentPolynomial R) (LaurentPolynomial S) = ∅ →
      Algebra.Etale (LaurentPolynomial R) (LaurentPolynomial S) := by
  letI : Algebra (LaurentPolynomial R) (LaurentPolynomial S) := laurentCoefficientAlgebra R S
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  intro hUnram
  have hCoeff : heightOneRamificationPrimes R S = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro q hq
    let p := q.asIdeal.under R
    letI : p.IsPrime := Ideal.IsPrime.comap _
    letI : q.asIdeal.LiesOver p := ⟨rfl⟩
    have hp : p.height = 1 := (height_eq_of_integral_hasGoingDown q.asIdeal).symm.trans hq.1
    exact hq.2 (isUnramifiedAt_of_heightOneUnramified_laurentPolynomial hInj p q.asIdeal hp hq.1 hUnram)
  letI : Algebra.Etale R S := hPurity S hInj hCoeff
  exact Algebra.Etale.of_equiv (laurentCoefficientBaseChange R S)

end

end EValuesFactorization
