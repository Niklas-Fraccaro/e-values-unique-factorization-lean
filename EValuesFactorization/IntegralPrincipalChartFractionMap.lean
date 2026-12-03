import EValuesFactorization.IntegralChartFractionMaps
import Mathlib.RingTheory.Localization.Away.Basic

/-! A rational chart lift is determined by its map on the original affine coordinates. -/

noncomputable section

namespace EValuesFactorization

/-- It suffices to check dominance before localizing the lower affine chart.
This applies when the lower map is a translation followed by the inclusion of
the lower coordinate ring into the function field. -/
theorem exists_integralPrincipalChartFractionMap
    {k A A' S K L : Type*} [CommRing k] [CommRing A] [CommRing A'] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A A'] [Algebra A' S] [Algebra.IsIntegral A' S]
    [Algebra k S] [Algebra k K] [Algebra k L] [Algebra S K] [IsScalarTower k S K]
    [IsFractionRing S K]
    (d : A) [IsLocalization.Away d A'] (f : S →ₐ[k] L)
    (hf : Function.Injective fun a : A => f (algebraMap A' S (algebraMap A A' a))) :
    ∃ F : K →ₐ[k] L, ∀ a : S, F (algebraMap S K a) = f a := by
  let g := f.toRingHom.comp (algebraMap A' S)
  have hg : Function.Injective g := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) g).mpr
    intro x y
    exact ⟨congrArg g, fun h => congrArg (algebraMap A A') (hf h)⟩
  exact ⟨integralChartFractionMap f hg, integralChartFractionMap_algebraMap f hg⟩

end EValuesFactorization
