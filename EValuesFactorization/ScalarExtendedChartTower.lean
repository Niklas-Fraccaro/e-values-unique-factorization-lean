import EValuesFactorization.ScalarExtendedPrincipalChart
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The precise scalar extension of the chart map is a localization and determines
the same fraction field as the scalar-extended affine ring. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k J S T : Type*} [Field k] [Field J] [Algebra k J] [CommRing S] [Algebra k S]
  [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]

local notation "R" => (J ⊗[k] S)
local notation "U" => (J ⊗[k] T)

set_option maxHeartbeats 1500000 in
/-- Scalar extension leaves a principal localization, with respect to the
literal base-changed algebra map and the scalar-extended denominator. -/
theorem scalarExtended_isLocalizationAway (d : S) [IsLocalization.Away d T] :
    let b := Algebra.TensorProduct.map (AlgHom.id J J) (IsScalarTower.toAlgHom k S T)
    letI : Algebra R U := b.toRingHom.toAlgebra
    IsLocalization.Away ((1 : J) ⊗ₜ[k] d) U := by
  intro b
  letI : Algebra R U := b.toRingHom.toAlgebra
  let c₀ := IsLocalization.algEquiv (Submonoid.powers d) (Localization.Away d) T
  let c := c₀.restrictScalars k
  have hc : c.toAlgHom.comp (IsScalarTower.toAlgHom k S (Localization.Away d)) =
      IsScalarTower.toAlgHom k S T := AlgHom.ext fun x => c₀.commutes x
  obtain ⟨e, he⟩ := exists_scalarExtendedPrincipalChart (J := J) d c
  let r : S →ₐ[k] R := Algebra.TensorProduct.includeRight
  let E : Localization.Away (r d) ≃ₐ[R] U := {
      e.toRingEquiv with
      commutes' := fun a => by
        change e (algebraMap R (Localization.Away (r d)) a) = b a
        rw [he, hc] }
  change IsLocalization.Away (r d) U
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (r d)) E

set_option maxHeartbeats 1000000 in
/-- A domain and any of its principal charts have the same function field.
This statement uses the prescribed literal algebra map into a field. -/
theorem isFractionRing_of_isLocalizationAway_of_isFractionRing
    {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K]
    [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K] [IsFractionRing B K]
    (d : A) [IsLocalization.Away d B] (hInj : Function.Injective (algebraMap A B)) :
    IsFractionRing A K := by
  have hSub : (nonZeroDivisors B).comap (algebraMap A B) = nonZeroDivisors A := by
    ext x
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact map_ne_zero_iff (algebraMap A B) hInj
  change IsLocalization (nonZeroDivisors A) K
  rw [← hSub]
  apply IsLocalization.localization_localization_isLocalization_of_has_all_units (Submonoid.powers d)
  intro x hx
  exact hx.mem_nonZeroDivisors

end EValuesFactorization
