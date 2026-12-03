import EValuesFactorization.FiniteChartFractionExtension
import EValuesFactorization.NormalGroupBigCell

/-! The finite extension of the principal chart normalizes the entire original affine group. -/

noncomputable section

namespace EValuesFactorization

open WideE

universe u

variable {k H U : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing U] [IsDomain U] [Algebra H U]

set_option maxHeartbeats 1500000 in
/-- The normalization in the enlarged chart's function field is finite
over the original group once the chart extension is finite and dominant. -/
theorem finite_normalization_of_finiteBigCellExtension (d : H)
    (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    [Algebra (Localization.Away d) U] [IsScalarTower H (Localization.Away d) U]
    [Module.Finite (Localization.Away d) U] (hInj : Function.Injective (algebraMap H U))
    (hFactorial : [IsDomain (Localization.Away d)] → UniqueFactorizationMonoid (Localization.Away d)) :
    Module.Finite H (integralClosure H (FractionRing U)) := by
  let L := FractionRing U
  let K := FractionRing H
  let A := Localization.Away d
  have hHL : Function.Injective (algebraMap H L) := by
    rw [IsScalarTower.algebraMap_eq H U L]
    exact (IsFractionRing.injective U L).comp hInj
  let f : K →+* L := IsFractionRing.lift hHL
  letI : Algebra K L := f.toAlgebra
  letI : IsScalarTower H K L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hHL a).symm
  have hd₀ : d ≠ 0 := by
    intro h
    exact hd (by rw [h, map_zero])
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors H
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd₀)
  have hu : IsUnit (algebraMap H K d) := isUnit_iff_ne_zero.mpr fun h =>
    hd₀ (IsFractionRing.injective H K (h.trans (map_zero (algebraMap H K)).symm))
  let ρ : A →+* K := IsLocalization.Away.lift d hu
  letI : Algebra A K := ρ.toAlgebra
  have hρ : ρ.comp (algebraMap H A) = algebraMap H K := IsLocalization.Away.lift_comp d hu
  letI : IsScalarTower H A L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply H U L, IsScalarTower.algebraMap_apply A U L,
      ← IsScalarTower.algebraMap_apply H A U]
  have h : (algebraMap K L).comp (algebraMap A K) = algebraMap A L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    change ((algebraMap K L).comp ρ).comp (algebraMap H A) = (algebraMap A L).comp (algebraMap H A)
    rw [RingHom.comp_assoc, hρ, ← IsScalarTower.algebraMap_eq H K L, ← IsScalarTower.algebraMap_eq H A L]
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun h a).symm
  letI : FiniteDimensional K L := finiteDimensional_fraction_of_finiteChart (A := A) (B := U)
  exact finite_normalization_of_factorialGroupChart (K := K) (L := L) d hd hFactorial

end EValuesFactorization
