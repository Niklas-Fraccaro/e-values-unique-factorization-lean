import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral

/-! Identification of a normal integral chart with the corresponding open of a normalization. -/

noncomputable section

namespace EValuesFactorization

/-- In the common field, an integral normal chart over a lower localization
is the localization of the integral closure at the same denominators. -/
theorem isLocalization_of_normal_integralChart
    {A Aₘ S B L : Type*}
    [CommRing A] [CommRing Aₘ] [CommRing S] [CommRing B] [Field L]
    [Algebra A Aₘ] [Algebra A S] [Algebra A B] [Algebra A L]
    [Algebra Aₘ B] [Algebra Aₘ L] [Algebra S B] [Algebra S L] [Algebra B L]
    [IsScalarTower A Aₘ B] [IsScalarTower A Aₘ L] [IsScalarTower A S B] [IsScalarTower A S L]
    [IsScalarTower Aₘ B L] [IsScalarTower S B L]
    [IsIntegralClosure S A L] [IsFractionRing B L] [Algebra.IsIntegral Aₘ B]
    (M : Submonoid A) [IsLocalization M Aₘ] :
    IsLocalization (Algebra.algebraMapSubmonoid S M) B := by
  have hB := IsFractionRing.injective B L
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨a, ha, hay⟩ := y.property
    change IsUnit (algebraMap S B (y : S))
    rw [← hay, ← IsScalarTower.algebraMap_apply A S B, IsScalarTower.algebraMap_apply A Aₘ B]
    exact (IsLocalization.map_units Aₘ ⟨a, ha⟩).map (algebraMap Aₘ B)
  · intro x
    have hInt : IsIntegral Aₘ (algebraMap B L x) :=
      (Algebra.IsIntegral.isIntegral (R := Aₘ) x).algebraMap
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M _ hInt
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hm
    refine ⟨(s, ⟨algebraMap A S m, ⟨m, m.property, rfl⟩⟩), hB ?_⟩
    change algebraMap B L (x * algebraMap S B (algebraMap A S m)) =
      algebraMap B L (algebraMap S B s)
    rw [map_mul, ← IsScalarTower.algebraMap_apply S B L, ← IsScalarTower.algebraMap_apply S B L, hs]
    rw [← IsScalarTower.algebraMap_apply A S L, Submonoid.smul_def, Algebra.smul_def, mul_comm]
  · intro x y hxy
    have hSL := IsIntegralClosure.algebraMap_injective S A L
    have h : x = y := hSL (by
      rw [IsScalarTower.algebraMap_apply S B L, IsScalarTower.algebraMap_apply S B L, hxy])
    exact ⟨1, by rw [h]⟩

end EValuesFactorization
