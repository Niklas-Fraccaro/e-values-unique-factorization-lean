import EValuesFactorization.IntegralClosureChart
import EValuesFactorization.ScalarExtendedChartTower

/-! The normal big cell, its inclusion and its fraction field form the
literal algebra towers of the normalized cover. -/

noncomputable section

namespace EValuesFactorization

variable {k H T : Type*} [Field k] [CommRing H] [Algebra k H] [CommRing T] [IsDomain T]
  [IsIntegrallyClosed T] [Algebra H T] [Algebra k T] [IsScalarTower k H T]

local notation "K" => FractionRing T
local notation "S" => integralClosure H K

/-- The chart over the principal open is a localization of the literal integral
closure, with compatible maps from the ground field, lower ring and chart into
its fraction field. -/
theorem normalizationBigCellTower (d : H)
    [Algebra (Localization.Away d) T] [IsScalarTower H (Localization.Away d) T]
    [Algebra.IsIntegral (Localization.Away d) T] :
    let b : S →ₐ[H] T := integralClosureToChart
    letI : Algebra S T := b.toRingHom.toAlgebra
    IsLocalization.Away (algebraMap H S d) T ∧ IsScalarTower H S T ∧
      IsScalarTower k S T ∧ IsScalarTower S T K ∧ IsFractionRing S K := by
  intro b
  letI : Algebra S T := b.toRingHom.toAlgebra
  letI : IsScalarTower H S T := IsScalarTower.of_algHom b
  letI : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k H T, IsScalarTower.algebraMap_apply k H S,
      ← IsScalarTower.algebraMap_apply H S T]
  letI : IsScalarTower S T K := IsScalarTower.of_algebraMap_eq fun x =>
    (algebraMap_integralClosureToChart x).symm
  letI : IsScalarTower H (Localization.Away d) K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply H T K, IsScalarTower.algebraMap_apply (Localization.Away d) T K,
      ← IsScalarTower.algebraMap_apply H (Localization.Away d) T]
  letI : IsLocalization.Away (algebraMap H S d) T := by
    change IsLocalization (Submonoid.powers (algebraMap H S d)) T
    rw [← Submonoid.map_powers]
    exact isLocalization_integralClosureChart (Aₘ := Localization.Away d) (U := T) (L := K) (Submonoid.powers d)
  have hB : Function.Injective (algebraMap S T) := by
    intro x y he
    apply Subtype.ext
    exact (algebraMap_integralClosureToChart x).symm.trans
      ((congrArg (algebraMap T K) he).trans (algebraMap_integralClosureToChart y))
  have hFrac : IsFractionRing S K :=
    isFractionRing_of_isLocalizationAway_of_isFractionRing (algebraMap H S d) hB
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hFrac⟩

end EValuesFactorization
