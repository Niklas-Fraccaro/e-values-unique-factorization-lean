import EValuesFactorization.HeightOneRamification
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.NumberTheory.RamificationInertia.Basic

/-! Relating the ideal ramification index to the normalized DVR valuation. -/

namespace EValuesFactorization

open IsLocalRing

/-- In a DVR pair, the ideal ramification index is the exponent of the upper
uniformizer in the image of the lower uniformizer. -/
theorem ramificationIdx_eq_uniformizerExponent
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    (f : R →+* S) {π : R} {τ : S} {e : ℕ}
    (hπ : Irreducible π) (hτ : Irreducible τ) (h : Associated (f π) (τ ^ e)) :
    Ideal.ramificationIdx f (maximalIdeal R) (maximalIdeal S) = e := by
  have hMap : Ideal.map f (maximalIdeal R) = maximalIdeal S ^ e := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer τ).mp hτ, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
    exact h
  apply Ideal.ramificationIdx_spec (le_of_eq hMap)
  rw [hMap, (IsDiscreteValuationRing.irreducible_iff_uniformizer τ).mp hτ,
    Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
  intro hd
  have hv := (IsDiscreteValuationRing.addVal_le_iff_dvd).mpr hd
  rw [hτ.addVal_pow, hτ.addVal_pow] at hv
  exact Nat.not_succ_le_self e (by exact_mod_cast hv)

/-- In a local DVR extension with separable residues, unramifiedness is
equivalent to ideal ramification index one. -/
theorem formallyUnramified_iff_ramificationIdx_eq_one
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    {π : R} {τ : S} {e : ℕ} (hπ : Irreducible π) (hτ : Irreducible τ)
    (h : Associated (algebraMap R S π) (τ ^ e)) :
    Algebra.FormallyUnramified R S ↔
      Ideal.ramificationIdx (algebraMap R S) (maximalIdeal R) (maximalIdeal S) = 1 := by
  rw [ramificationIdx_eq_uniformizerExponent (algebraMap R S) hπ hτ h]
  exact formallyUnramified_iff_uniformizer_exponent_one hπ hτ h

/-- The ideal index criterion needs only an injective local map of DVRs.
The uniformizer exponent is determined inside the upper DVR. -/
theorem formallyUnramified_iff_ramificationIdx_eq_one_of_injective
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    (h : Function.Injective (algebraMap R S)) :
    Algebra.FormallyUnramified R S ↔
      Ideal.ramificationIdx (algebraMap R S) (maximalIdeal R) (maximalIdeal S) = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨τ, hτ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hπS : algebraMap R S π ≠ 0 := (map_ne_zero_iff _ h).mpr hπ.ne_zero
  obtain ⟨_, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hπS hτ
  exact formallyUnramified_iff_ramificationIdx_eq_one hπ hτ he

/-- In a Dedekind domain, localizing at a nonzero prime contributes
ramification index one at that prime. -/
theorem ramificationIdx_atPrime_localization
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) :
    Ideal.ramificationIdx (algebraMap B (Localization.AtPrime q)) q
      (maximalIdeal (Localization.AtPrime q)) = 1 := by
  let S := Localization.AtPrime q
  letI : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq S
  have hMap : Ideal.map (algebraMap B S) q = maximalIdeal S :=
    Localization.AtPrime.map_eq_maximalIdeal (I := q)
  apply Ideal.ramificationIdx_spec (by rw [hMap, pow_one])
  rw [hMap]
  obtain ⟨τ, hτ⟩ := IsDiscreteValuationRing.exists_irreducible S
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer τ).mp hτ, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton]
  intro h
  have hv := (IsDiscreteValuationRing.addVal_le_iff_dvd).mpr h
  have hVal : IsDiscreteValuationRing.addVal S τ = 1 := by
    simpa only [pow_one, Nat.cast_one] using hτ.addVal_pow 1
  rw [hτ.addVal_pow, hVal] at hv
  exact Nat.not_succ_le_self 1 (by exact_mod_cast hv)

end EValuesFactorization
