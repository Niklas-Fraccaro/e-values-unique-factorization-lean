import EValuesFactorization.LocalizationRamification
import EValuesFactorization.TensorNormalizationEtaleCriterion
import Mathlib.RingTheory.Smooth.Locus

/-! Étaleness and finite normal domain purity on principal open covers. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- An étale localized chart gives a formally étale local ring at every
prime where the denominators of the chart are invertible. -/
theorem formallyEtale_atPrime_of_etale_localizationChart
    {R A D B : Type} [CommRing R] [CommRing A] [CommRing D] [CommRing B]
    [Algebra R A] [Algebra R D] [Algebra R B] [Algebra A B] [Algebra D B]
    [IsScalarTower R A B] [IsScalarTower R D B] (M : Submonoid R) [IsLocalization M A]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B] [Algebra.Etale A B]
    (q : Ideal D) [q.IsPrime] (hq : Algebra.algebraMapSubmonoid D M ≤ q.primeCompl) :
    Algebra.FormallyEtale R (Localization.AtPrime q) := by
  let N := Algebra.algebraMapSubmonoid D M
  let T := Localization.AtPrime q
  letI : Algebra B T := IsLocalization.localizationAlgebraOfSubmonoidLe B T N q.primeCompl hq
  letI : IsScalarTower D B T := IsLocalization.localization_isScalarTower_of_submonoid_le B T N q.primeCompl hq
  letI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R D T, IsScalarTower.algebraMap_apply D B T,
      ← IsScalarTower.algebraMap_apply R D B]
  letI : IsLocalization (q.primeCompl.map (algebraMap D B)) T :=
    IsLocalization.isLocalization_of_submonoid_le B T N q.primeCompl hq
  letI : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_isLocalization M
  letI : Algebra.FormallyEtale R B := Algebra.FormallyEtale.comp R A B
  letI : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization (q.primeCompl.map (algebraMap D B))
  exact Algebra.FormallyEtale.comp R B T

set_option maxHeartbeats 1300000 in
/-- Étaleness of a finitely presented algebra can be checked after
localizing the base on a principal open cover. -/
theorem etale_of_principalOpenCover
    {R D : Type} [CommRing R] [CommRing D] [Algebra R D] [Algebra.FinitePresentation R D]
    (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ a ∈ s, Algebra.Etale (Localization.Away a) (Localization.Away a ⊗[R] D)) :
    Algebra.Etale R D := by
  have hLocal (Q : PrimeSpectrum D) : Algebra.FormallyEtale R (Localization.AtPrime Q.asIdeal) := by
    obtain ⟨a, ha, hQa⟩ : ∃ a ∈ s, algebraMap R D a ∉ Q.asIdeal := by
      by_contra! hAll
      have hTop : Ideal.span s ≤ Q.asIdeal.comap (algebraMap R D) := Ideal.span_le.mpr hAll
      exact (Q.asIdeal.comap_ne_top (algebraMap R D) Q.isPrime.ne_top) (top_le_iff.mp (hs ▸ hTop))
    let A := Localization.Away a
    let B := A ⊗[R] D
    letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower R D B := Algebra.TensorProduct.right_isScalarTower
    letI : IsLocalization (Algebra.algebraMapSubmonoid D (Submonoid.powers a)) B :=
      baseChange_isLocalization (Submonoid.powers a)
    have hMN : Algebra.algebraMapSubmonoid D (Submonoid.powers a) ≤ Q.asIdeal.primeCompl := by
      change (Submonoid.powers a).map (algebraMap R D) ≤ Q.asIdeal.primeCompl
      rw [Submonoid.map_powers]
      exact Submonoid.powers_le.mpr hQa
    letI : Algebra.Etale A B := h a ha
    exact formallyEtale_atPrime_of_etale_localizationChart (A := A) (D := D) (B := B)
      (Submonoid.powers a) Q.asIdeal hMN
  letI : Algebra.FormallySmooth R D :=
    Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_of_forall fun Q =>
      (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).2)
  letI : Algebra.FormallyUnramified R D :=
    Algebra.unramifiedLocus_eq_univ_iff.mp (Set.eq_univ_of_forall fun Q =>
      (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).1)
  exact ⟨Algebra.FormallyEtale.of_unramified_and_smooth, inferInstance⟩

set_option maxHeartbeats 1500000 in
/-- Étaleness on all localizations at nonmaximal base primes gives formal
étaleness on the open defined by any element of the maximal ideal. -/
theorem formallyEtale_away_of_puncturedSpectrum
    {R B : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] {a : R} (ha : a ∈ IsLocalRing.maximalIdeal R)
    (h : ∀ (P : Ideal R) [P.IsPrime], P ≠ IsLocalRing.maximalIdeal R →
      Algebra.Etale (Localization.AtPrime P) (Localization.AtPrime P ⊗[R] B)) :
    Algebra.FormallyEtale R (Localization.Away (algebraMap R B a)) := by
  let C := Localization.Away (algebraMap R B a)
  let M := Submonoid.powers (algebraMap R B a)
  letI : Algebra.FinitePresentation B C := IsLocalization.Away.finitePresentation (algebraMap R B a)
  letI : Algebra.FinitePresentation R C := Algebra.FinitePresentation.trans R B C
  have hLocal (Q : PrimeSpectrum C) : Algebra.FormallyEtale R (Localization.AtPrime Q.asIdeal) := by
    let q := Q.asIdeal.under B
    letI : q.IsPrime := Ideal.IsPrime.comap _
    let P := q.under R
    letI : P.IsPrime := Ideal.IsPrime.comap _
    have hP : P ≠ IsLocalRing.maximalIdeal R := by
      intro heq
      have hMemP : a ∈ P := heq.symm ▸ ha
      have hMem : algebraMap B C (algebraMap R B a) ∈ Q.asIdeal := hMemP
      exact Q.isPrime.ne_top (Q.asIdeal.eq_top_of_isUnit_mem hMem (IsLocalization.Away.algebraMap_isUnit _))
    let A := Localization.AtPrime P
    let D := A ⊗[R] B
    letI : Algebra.Etale A D := h P hP
    letI : Algebra B D := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower R B D := Algebra.TensorProduct.right_isScalarTower
    letI : IsLocalization (Algebra.algebraMapSubmonoid B P.primeCompl) D := baseChange_isLocalization P.primeCompl
    have hAvoid : Algebra.algebraMapSubmonoid B P.primeCompl ≤ q.primeCompl := by
      rintro _ ⟨t, ht, rfl⟩
      exact ht
    letI : Algebra.FormallyEtale R (Localization.AtPrime q) :=
      formallyEtale_atPrime_of_etale_localizationChart (A := A) (B := D) P.primeCompl q hAvoid
    let T := Localization.AtPrime Q.asIdeal
    letI : Algebra B T := ((algebraMap C T).comp (algebraMap B C)).toAlgebra
    letI : IsScalarTower B C T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap C T (algebraMap R C r) = algebraMap C T (algebraMap B C (algebraMap R B r))
      rw [IsScalarTower.algebraMap_apply R B C]
    letI : IsLocalization.AtPrime T q := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T Q.asIdeal
    let e : Localization.AtPrime q ≃ₐ[R] T :=
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) T).restrictScalars R
    exact Algebra.FormallyEtale.of_equiv e
  letI : Algebra.FormallySmooth R C := Algebra.smoothLocus_eq_univ_iff.mp
    (Set.eq_univ_of_forall fun Q => (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).2)
  letI : Algebra.FormallyUnramified R C := Algebra.unramifiedLocus_eq_univ_iff.mp
    (Set.eq_univ_of_forall fun Q => (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).1)
  exact Algebra.FormallyEtale.of_unramified_and_smooth

set_option maxHeartbeats 1300000 in
/-- A normal finite extension is étale if height-one purity holds on a
principal open cover of the base. -/
theorem heightOnePurityForFiniteNormalDomains_of_principalOpenCover
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (s : Set R) (hs : Ideal.span s = ⊤) (hs₀ : ∀ a ∈ s, a ≠ 0)
    (h : ∀ a ∈ s, HeightOnePurityForFiniteNormalDomains (Localization.Away a)) :
    HeightOnePurityForFiniteNormalDomains R := by
  intro D _ _ _ _ _ hInject hUnram
  letI : Algebra.FinitePresentation R D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply etale_of_principalOpenCover s hs
  intro a ha
  let A := Localization.Away a
  let B := A ⊗[R] D
  let M := Submonoid.powers a
  let N := M.map (algebraMap R D)
  letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization N B := baseChange_isLocalization M
  have hN : N ≤ D⁰ := by
    rw [show N = Submonoid.powers (algebraMap R D a) from Submonoid.map_powers _ _]
    exact powers_le_nonZeroDivisors_of_noZeroDivisors ((map_ne_zero_iff _ hInject).mpr (hs₀ a ha))
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors (S := B) D hN
  letI : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B N hN
  letI : Module.Flat R A := IsLocalization.flat A M
  exact h a ha B (Algebra.TensorProduct.includeLeft_injective (S := A) hInject)
    (heightOneRamificationPrimes_eq_empty_of_localization M hUnram)

end

end EValuesFactorization
