import EValuesFactorization.ValuationInertiaAtPrime
import EValuesFactorization.ValuationInertiaTower

/-! Surjectivity of inertia restriction for a tower of finite Galois normalizations. -/

namespace EValuesFactorization

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- In a finite Galois tower the inertia of a localized prime maps onto the
inertia of the prime below it. The residue characteristic is zero. -/
theorem map_valuationInertia_restrict_eq_of_primeTower_of_tower
    {A B C K L : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [CommRing C] [IsDedekindDomain C] [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional K F] [FiniteDimensional F L] [IsGalois K F] [IsGalois F L]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Module.Finite A B] [Module.Finite B C] [Module.Finite A C]
    [Algebra A K] [IsFractionRing A K] [Algebra B F] [IsFractionRing B F]
    [Algebra A F] [IsScalarTower A K F] [IsScalarTower A B F]
    [Algebra C L] [IsFractionRing C L] [Algebra B L] [Algebra A L]
    [IsScalarTower B F L] [IsScalarTower B C L] [IsScalarTower A C L] [IsScalarTower A K L]
    [IsIntegralClosure B A F] [IsIntegralClosure C B L] [IsIntegralClosure C A L]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) [CharZero (A ⧸ p)]
    (q : Ideal B) [q.IsMaximal] [q.LiesOver p] (Q : Ideal C) [Q.IsMaximal] [Q.LiesOver q] [Q.LiesOver p]
    (W : ValuationSubring L)
    [Algebra C W] [IsScalarTower C W L] [IsLocalization Q.primeCompl W]
    [Algebra B (W.comap (algebraMap F L))] [IsScalarTower B (W.comap (algebraMap F L)) F]
    [IsLocalization q.primeCompl (W.comap (algebraMap F L))]
    (hQ : (IsLocalRing.maximalIdeal W).comap (algebraMap C W) = Q)
    (hq : (IsLocalRing.maximalIdeal (W.comap (algebraMap F L))).comap
      (algebraMap B (W.comap (algebraMap F L))) = q) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  have hAB : Function.Injective (algebraMap A B) := by
    intro a b h
    have h' := congrArg (algebraMap B F) h
    rw [← IsScalarTower.algebraMap_apply A B F, ← IsScalarTower.algebraMap_apply A B F,
      IsScalarTower.algebraMap_apply A K F, IsScalarTower.algebraMap_apply A K F] at h'
    exact IsFractionRing.injective A K ((algebraMap K F).injective h')
  have hBC : Function.Injective (algebraMap B C) := by
    intro a b h
    have h' := congrArg (algebraMap C L) h
    rw [← IsScalarTower.algebraMap_apply B C L, ← IsScalarTower.algebraMap_apply B C L,
      IsScalarTower.algebraMap_apply B F L, IsScalarTower.algebraMap_apply B F L] at h'
    exact IsFractionRing.injective B F ((algebraMap F L).injective h')
  have hAC : Function.Injective (algebraMap A C) := by
    rw [IsScalarTower.algebraMap_eq A B C]
    exact hBC.comp hAB
  have hq₀ : q ≠ ⊥ := by
    intro h
    exact hp ((Ideal.over_def q p).trans (h ▸ Ideal.comap_bot_of_injective _ hAB))
  have hqMap : q.map (algebraMap B C) ≠ ⊥ := fun h =>
    hq₀ ((Ideal.map_eq_bot_iff_of_injective hBC).mp h)
  have hpMap : p.map (algebraMap A C) ≠ ⊥ := fun h =>
    hp ((Ideal.map_eq_bot_iff_of_injective hAC).mp h)
  have hTower := Ideal.ramificationIdx_algebra_tower (p := p) (P := q) (Q := Q)
    hqMap hpMap (Ideal.map_le_iff_le_comap.mpr (Ideal.over_def Q q).le)
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : CharZero (B ⧸ q) := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (A ⧸ p) (B ⧸ q))
  have hLower := card_valuationInertia_eq_ramificationIdx (K := K) p hp q (W.comap (algebraMap F L)) hq
  have hUpper := card_valuationInertia_eq_ramificationIdx (K := K) p hp Q W hQ
  have hRelative := card_valuationInertia_eq_ramificationIdx (K := F) q hq₀ Q W hQ
  apply map_valuationInertia_restrict_eq_of_card_of_tower W F
  rw [hUpper, hRelative, hLower, hTower, mul_comm]

/-- Inertia restricts surjectively between the localized primes of a finite
Galois tower over a Dedekind base with residue characteristic zero. -/
theorem map_valuationInertia_restrict_eq_of_primeTower
    {A B C K L : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [CommRing C] [IsDedekindDomain C] [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F] [IsGalois F L]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Module.Finite A B] [Module.Finite B C] [Module.Finite A C]
    [Algebra A K] [IsFractionRing A K] [Algebra B F] [IsFractionRing B F]
    [Algebra A F] [IsScalarTower A K F] [IsScalarTower A B F]
    [Algebra C L] [IsFractionRing C L] [Algebra B L] [Algebra A L]
    [IsScalarTower B F L] [IsScalarTower B C L] [IsScalarTower A C L] [IsScalarTower A K L]
    [IsIntegralClosure B A F] [IsIntegralClosure C B L] [IsIntegralClosure C A L]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) [CharZero (A ⧸ p)]
    (q : Ideal B) [q.IsMaximal] [q.LiesOver p] (Q : Ideal C) [Q.IsMaximal] [Q.LiesOver q] [Q.LiesOver p]
    (W : ValuationSubring L)
    [Algebra C W] [IsScalarTower C W L] [IsLocalization Q.primeCompl W]
    [Algebra B (W.comap (algebraMap F L))] [IsScalarTower B (W.comap (algebraMap F L)) F]
    [IsLocalization q.primeCompl (W.comap (algebraMap F L))]
    (hQ : (IsLocalRing.maximalIdeal W).comap (algebraMap C W) = Q)
    (hq : (IsLocalRing.maximalIdeal (W.comap (algebraMap F L))).comap
      (algebraMap B (W.comap (algebraMap F L))) = q) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) :=
  map_valuationInertia_restrict_eq_of_primeTower_of_tower F p hp q Q W hQ hq

end EValuesFactorization
