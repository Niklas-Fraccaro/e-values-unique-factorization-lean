import EValuesFactorization.LocalizationRamification
import EValuesFactorization.TensorNormalizationEtaleCriterion
import Mathlib.RingTheory.Smooth.Locus

/-! Étaleness and finite normal domain purity on principal open covers. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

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
    let T := Localization.AtPrime Q.asIdeal
    let M := (Submonoid.powers a).map (algebraMap R D)
    let N := Q.asIdeal.primeCompl
    letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower R D B := Algebra.TensorProduct.right_isScalarTower
    letI : IsLocalization M B := baseChange_isLocalization (Submonoid.powers a)
    have hMN : M ≤ N := by
      rw [show M = Submonoid.powers (algebraMap R D a) from Submonoid.map_powers _ _]
      exact Submonoid.powers_le.mpr hQa
    letI : Algebra B T := IsLocalization.localizationAlgebraOfSubmonoidLe B T M N hMN
    letI : IsScalarTower D B T := IsLocalization.localization_isScalarTower_of_submonoid_le B T M N hMN
    letI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R D T, IsScalarTower.algebraMap_apply R D B,
        ← IsScalarTower.algebraMap_apply D B T]
    letI : IsLocalization (N.map (algebraMap D B)) T :=
      IsLocalization.isLocalization_of_submonoid_le B T M N hMN
    letI : Algebra.Etale A B := h a ha
    letI : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
    letI : Algebra.FormallyEtale R B := Algebra.FormallyEtale.comp R A B
    letI : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization (N.map (algebraMap D B))
    exact Algebra.FormallyEtale.comp R B T
  letI : Algebra.FormallySmooth R D :=
    Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_of_forall fun Q =>
      (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).2)
  letI : Algebra.FormallyUnramified R D :=
    Algebra.unramifiedLocus_eq_univ_iff.mp (Set.eq_univ_of_forall fun Q =>
      (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (hLocal Q)).1)
  exact ⟨Algebra.FormallyEtale.of_unramified_and_smooth, inferInstance⟩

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
