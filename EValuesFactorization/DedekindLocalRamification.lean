import EValuesFactorization.RamificationIdxDVR
import EValuesFactorization.RamificationResidueField
import EValuesFactorization.ValuationInertiaAtPrime

/-! Local unramifiedness and inertia in finite Dedekind normalizations. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

set_option maxHeartbeats 1500000 in
/-- Computing the ramification index in the local rings of a prime pair
gives the ideal ramification index over the original Dedekind domains. -/
theorem ramificationIdx_localRingHom_eq
    {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (hAB : Function.Injective (algebraMap A B))
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥) (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    Ideal.ramificationIdx (Localization.localRingHom p q (algebraMap A B) Ideal.LiesOver.over)
      (maximalIdeal (Localization.AtPrime p)) (maximalIdeal (Localization.AtPrime q)) =
    Ideal.ramificationIdx (algebraMap A B) p q := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let f := Localization.localRingHom p q (algebraMap A B) Ideal.LiesOver.over
  letI : Algebra Rp Sq := f.toAlgebra
  letI : IsScalarTower A Rp Sq := IsScalarTower.of_algebraMap_eq fun a =>
    (Localization.localRingHom_to_map p q (algebraMap A B) Ideal.LiesOver.over a).symm
  have hq : q ≠ ⊥ := fun h =>
    hp ((Ideal.over_def q p).trans (h ▸ Ideal.comap_bot_of_injective _ hAB))
  letI : IsDiscreteValuationRing Rp :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp Rp
  letI : IsDiscreteValuationRing Sq :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq Sq
  have hA : Function.Injective (algebraMap A Sq) :=
    (IsLocalization.injective Sq q.primeCompl_le_nonZeroDivisors).comp hAB
  have hpSq : p.map (algebraMap A Sq) ≠ ⊥ := fun h =>
    hp ((Ideal.map_eq_bot_iff_of_injective hA).mp h)
  have hqSq : q.map (algebraMap B Sq) ≠ ⊥ := fun h =>
    hq ((Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective Sq q.primeCompl_le_nonZeroDivisors)).mp h)
  have hAbove : q.map (algebraMap B Sq) = maximalIdeal Sq :=
    Localization.AtPrime.map_eq_maximalIdeal (I := q)
  have hB := Ideal.ramificationIdx_algebra_tower (p := p) (P := q) (Q := maximalIdeal Sq)
    hqSq hpSq hAbove.le
  have hMap : (maximalIdeal Rp).map (algebraMap Rp Sq) = p.map (algebraMap A Sq) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p), Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hLe : (maximalIdeal Rp).map (algebraMap Rp Sq) ≤ maximalIdeal Sq := by
    rw [hMap, ← hAbove, IsScalarTower.algebraMap_eq A B Sq, ← Ideal.map_map]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (Ideal.over_def q p).le)
  have hR := Ideal.ramificationIdx_algebra_tower (p := p) (P := maximalIdeal Rp) (Q := maximalIdeal Sq)
    (by rw [hMap]; exact hpSq) hpSq hLe
  rw [ramificationIdx_atPrime_localization q hq, mul_one] at hB
  rw [ramificationIdx_atPrime_localization p hp, one_mul] at hR
  exact hR.symm.trans hB

set_option maxHeartbeats 1500000 in
/-- With residue characteristic zero, the finite inertia group is trivial
exactly when the normalization is unramified at its center. -/
theorem valuationInertia_eq_bot_iff_isUnramifiedAt_center
    {A B K L : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [IsGalois K L] [IsIntegralClosure B A L]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) [CharZero (A ⧸ p)] (q : Ideal B) [q.IsMaximal]
    [q.LiesOver p] (W : ValuationSubring L) [Algebra B W] [IsScalarTower B W L]
    [IsLocalization q.primeCompl W]
    (hC : (maximalIdeal W).comap (algebraMap B W) = q) :
    valuationInertia (K := K) W = ⊥ ↔ Algebra.IsUnramifiedAt A q := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let f := Localization.localRingHom p q (algebraMap A B) Ideal.LiesOver.over
  have hAB : Function.Injective (algebraMap A B) := by
    intro a b h
    have h' := congrArg (algebraMap B L) h
    rw [← IsScalarTower.algebraMap_apply A B L, ← IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L] at h'
    exact IsFractionRing.injective A K ((algebraMap K L).injective h')
  have hq : q ≠ ⊥ := fun h =>
    hp ((Ideal.over_def q p).trans (h ▸ Ideal.comap_bot_of_injective _ hAB))
  letI : IsDiscreteValuationRing Rp :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp Rp
  letI : IsDiscreteValuationRing Sq :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq Sq
  letI : CharZero p.ResidueField := charZero_of_injective_algebraMap
    (IsFractionRing.injective (A ⧸ p) p.ResidueField)
  letI : Algebra Rp Sq := f.toAlgebra
  letI : IsLocalHom (algebraMap Rp Sq) := Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  letI : IsScalarTower A Rp Sq := IsScalarTower.of_algebraMap_eq fun a =>
    (Localization.localRingHom_to_map p q (algebraMap A B) Ideal.LiesOver.over a).symm
  letI : Algebra.EssFiniteType Rp Sq := .of_comp A _ _
  letI : Algebra.IsIntegral p.ResidueField q.ResidueField := isIntegral_residueField_of_isIntegral p q
  letI : Algebra.IsSeparable (ResidueField Rp) (ResidueField Sq) := by
    change Algebra.IsSeparable p.ResidueField q.ResidueField
    exact Algebra.IsSeparable.of_integral _ _
  have hf : Function.Injective f := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq p.primeCompl f).2 fun x y => ?_
    refine ⟨congrArg f, fun h => ?_⟩
    simp only [f, Rp, Sq, Localization.localRingHom_to_map] at h
    exact congrArg (algebraMap A Rp) (hAB (IsLocalization.injective Sq q.primeCompl_le_nonZeroDivisors h))
  rw [← Subgroup.card_eq_one, card_valuationInertia_eq_ramificationIdx (K := K) p hp q W hC,
    ← ramificationIdx_localRingHom_eq hAB p hp q]
  exact (formallyUnramified_iff_ramificationIdx_eq_one_of_injective hf).symm.trans
    ⟨fun _ => .comp A Rp Sq, fun _ => .of_comp A Rp Sq⟩

end

end EValuesFactorization
