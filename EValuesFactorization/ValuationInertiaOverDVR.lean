import EValuesFactorization.ValuationCenterLocalization
import EValuesFactorization.ValuationInertiaAtPrime
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! Finite inertia for an arbitrary prolongation of a discrete valuation. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

set_option maxHeartbeats 1450000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The cardinal of the inertia of a prolongation of a DVR is the
ramification index at its center in the finite Galois normalization. -/
theorem valuationProlongation_card_inertia_eq_ramificationIdx
    {R K L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L] [CharZero (ResidueField R)]
    (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K) :
    ∃ (q : Ideal (integralClosure R L)), q.IsMaximal ∧ q.LiesOver (maximalIdeal R) ∧
      Nat.card (valuationInertia (K := K) W) =
        Ideal.ramificationIdx (algebraMap R (integralClosure R L)) (maximalIdeal R) q := by
  let D := integralClosure R L
  let p := maximalIdeal R
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension (A := R) K L
  letI : IsDedekindDomain D := integralClosure.isDedekindDomain R K L
  letI : Module.Finite R D := IsIntegralClosure.finite R K L D
  let ρ := fromProlongedValuation W hW
  letI : IsLocalHom ρ := isLocalHom_fromProlongedValuation W hW
  have hR (a : R) : algebraMap R L a ∈ W := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (ρ a).property
  let j := normalizationInclusionOfValuation W hR
  letI : Algebra D W := j.toAlgebra
  have hj : W.toSubring.subtype.comp j = algebraMap D L :=
    RingHom.ext (normalizationInclusionOfValuation_apply W hR)
  letI : IsScalarTower D W L := IsScalarTower.of_algebraMap_eq fun d =>
    (RingHom.congr_fun hj d).symm
  let q := (maximalIdeal W).comap j
  letI : q.IsPrime := (maximalIdeal W).comap_isPrime j
  have hComm : j.comp (algebraMap R D) = ρ := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change (j (algebraMap R D a) : L) = algebraMap K L (algebraMap R K a)
    exact (RingHom.congr_fun hj (algebraMap R D a)).trans (by
      rw [← IsScalarTower.algebraMap_apply R D L, ← IsScalarTower.algebraMap_apply R K L])
  have hOver : q.comap (algebraMap R D) = p := by
    change ((maximalIdeal W).comap j).comap (algebraMap R D) = p
    rw [Ideal.comap_comap, hComm]
    exact ((IsLocalRing.local_hom_TFAE ρ).out 0 4).mp (inferInstance : IsLocalHom ρ)
  letI : q.LiesOver p := ⟨hOver.symm⟩
  have hMax : (q.comap (algebraMap R D)).IsMaximal := hOver.symm ▸ (inferInstance : p.IsMaximal)
  letI : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q hMax
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp : p ≠ ⊥ := by
    change maximalIdeal R ≠ ⊥
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact fun h => hπ.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hq : q ≠ ⊥ := fun h =>
    hp (hOver.symm.trans (h ▸ Ideal.comap_bot_of_injective _ (normalization_algebraMap_injective (K := K))))
  letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hq (Localization.AtPrime q)
  letI : IsLocalization q.primeCompl W := valuationSubring_isLocalization_atCenter W j hj
  letI : CharZero (R ⧸ p) := inferInstanceAs (CharZero (ResidueField R))
  exact ⟨q, inferInstance, inferInstance, card_valuationInertia_eq_ramificationIdx p hp q W rfl⟩

end

end EValuesFactorization
