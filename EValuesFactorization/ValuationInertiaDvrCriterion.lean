import EValuesFactorization.DedekindLocalRamification
import EValuesFactorization.ValuationInertiaDvrTower
import EValuesFactorization.ValuationProlongationExistence

/-! Triviality of inertia at all prolongations of a discrete valuation. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Trivial inertia at every prolongation of a discrete valuation is
equivalent to unramifiedness of the finite Galois normalization. -/
theorem forall_trivial_valuationInertia_iff_unramified_dvrNormalization
    {R K L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L] [CharZero (ResidueField R)] :
    (∀ W : ValuationSubring L, W.comap (algebraMap K L) = valuationSubringOfFractionRing R K →
      valuationInertia (K := K) W = ⊥) ↔
      ∀ (q : Ideal (integralClosure R L)) [q.IsMaximal] [q.LiesOver (maximalIdeal R)],
        Algebra.IsUnramifiedAt R q := by
  let D := integralClosure R L
  let p := maximalIdeal R
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension K L
  letI : IsDedekindDomain D := integralClosure.isDedekindDomain R K L
  letI : Module.Finite R D := IsIntegralClosure.finite R K L D
  letI : CharZero (R ⧸ p) := inferInstanceAs (CharZero (ResidueField R))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp : p ≠ ⊥ := by
    change maximalIdeal R ≠ ⊥
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact fun h => hπ.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hq₀ (q : Ideal D) [q.LiesOver p] : q ≠ ⊥ := fun h =>
    hp ((Ideal.over_def q p).trans (h ▸ Ideal.comap_bot_of_injective _
      (normalization_algebraMap_injective (K := K))))
  constructor
  · intro h q _ _
    let S := Localization.AtPrime q
    letI : IsDiscreteValuationRing S := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      D (hq₀ q) S
    letI : Algebra S L := fractionFieldAlgebraAtPrime q
    letI : IsScalarTower D S L := IsScalarTower.of_algebraMap_eq fun d =>
      (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
    letI : IsFractionRing S L :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl S L
    let W := valuationSubringOfFractionRing S L
    let ρ : S →+* W := (algebraMap S L).codRestrict W.toSubring fun x => ⟨x, rfl⟩
    let e : S ≃+* W := RingEquiv.ofBijective ρ ⟨
      fun _ _ he => IsFractionRing.injective S L (congrArg Subtype.val he),
      fun ⟨_, ⟨s, hs⟩⟩ => ⟨s, Subtype.ext hs⟩⟩
    letI : IsLocalHom ρ := isLocalHom_of_leftInverse e.symm.toRingHom e.symm_apply_apply
    let f : R →+* S := (algebraMap D S).comp (algebraMap R D)
    have hf : (maximalIdeal S).comap f = p := by
      change (maximalIdeal S).comap ((algebraMap D S).comp (algebraMap R D)) = p
      rw [← Ideal.comap_comap, Localization.AtPrime.comap_maximalIdeal]
      exact (Ideal.over_def q p).symm
    letI : IsLocalHom f := ((local_hom_TFAE f).out 4 0).mp hf
    have hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K := by
      apply comap_valuationSubringOfFractionRing_of_localHom f
      apply RingHom.ext
      intro a
      change algebraMap S L (algebraMap D S (algebraMap R D a)) =
        algebraMap K L (algebraMap R K a)
      rw [← IsScalarTower.algebraMap_apply D S L, ← IsScalarTower.algebraMap_apply R D L,
        IsScalarTower.algebraMap_apply R K L]
    let j := ρ.comp (algebraMap D S)
    have hρ : (maximalIdeal W).comap ρ = maximalIdeal S :=
      ((local_hom_TFAE ρ).out 0 4).mp (inferInstance : IsLocalHom ρ)
    have hq : (maximalIdeal W).comap j = q := by
      change (maximalIdeal W).comap (ρ.comp (algebraMap D S)) = q
      rw [← Ideal.comap_comap, hρ, Localization.AtPrime.comap_maximalIdeal]
    letI : Algebra D W := j.toAlgebra
    have hj : W.toSubring.subtype.comp j = algebraMap D L :=
      RingHom.ext fun d => (IsScalarTower.algebraMap_apply D S L d).symm
    letI : IsScalarTower D W L := IsScalarTower.of_algebraMap_eq fun d => (RingHom.congr_fun hj d).symm
    let e' : S ≃ₐ[D] W := { e with commutes' := fun _ => rfl }
    letI : IsLocalization q.primeCompl W := IsLocalization.isLocalization_of_algEquiv q.primeCompl e'
    exact (valuationInertia_eq_bot_iff_isUnramifiedAt_center (K := K) p hp q W hq).mp (h W hW)
  · intro h W hW
    have hR (a : R) : algebraMap R L a ∈ W := by
      rw [IsScalarTower.algebraMap_apply R K L]
      exact (fromProlongedValuation W hW a).property
    let j := normalizationInclusionOfValuation W hR
    let q := (maximalIdeal W).comap j
    letI : Algebra D W := j.toAlgebra
    have hj : W.toSubring.subtype.comp j = algebraMap D L :=
      RingHom.ext (normalizationInclusionOfValuation_apply W hR)
    letI : IsScalarTower D W L := IsScalarTower.of_algebraMap_eq fun d => (RingHom.congr_fun hj d).symm
    letI : q.IsPrime := (maximalIdeal W).comap_isPrime j
    letI : q.LiesOver p := normalizationCenter_liesOver_maximalIdeal W hW hR
    letI : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q
      ((Ideal.over_def q p) ▸ (inferInstance : p.IsMaximal))
    letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D (hq₀ q) _
    letI : IsLocalization q.primeCompl W := valuationSubring_isLocalization_atCenter W j hj
    exact (valuationInertia_eq_bot_iff_isUnramifiedAt_center (K := K) p hp q W rfl).mpr (h q)

set_option maxHeartbeats 1500000 in
/-- Trivial images of absolute inertia at every prolongation are equivalent
to unramifiedness in the chosen finite Galois subextension. -/
theorem forall_trivial_absoluteInertia_image_iff_unramified_dvrNormalization
    {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field Ω] [Algebra R K] [IsFractionRing R K] [Algebra K Ω]
    [IsGalois K Ω] [CharZero (ResidueField R)] (F : FiniteGaloisIntermediateField K Ω) :
    letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
    (∀ W : ValuationSubring Ω, W.comap (algebraMap K Ω) = valuationSubringOfFractionRing R K →
      (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) F) = ⊥) ↔
      ∀ (q : Ideal (integralClosure R F)) [q.IsMaximal] [q.LiesOver (maximalIdeal R)],
        Algebra.IsUnramifiedAt R q := by
  letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine Iff.trans ?_
    (forall_trivial_valuationInertia_iff_unramified_dvrNormalization (R := R) (K := K) (L := F))
  constructor
  · intro h U hU
    obtain ⟨W, hW⟩ := exists_valuationProlongation (R := U) (algebraMap F Ω)
    have hU₀ : valuationSubringOfFractionRing U F = U := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact u.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hU₀] at hW
    have hW₀ : W.comap (algebraMap K Ω) = valuationSubringOfFractionRing R K := by
      rw [IsScalarTower.algebraMap_eq K F Ω, ← ValuationSubring.comap_comap, hW, hU]
    have hSurj := map_valuationInertia_restrict_eq_of_dvrProlongation_absolute W hW₀ F
    rw [hW, h W hW₀] at hSurj
    exact hSurj.symm
  · intro h W hW
    have hU : (W.comap (algebraMap F Ω)).comap (algebraMap K F) = valuationSubringOfFractionRing R K := by
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K F Ω, hW]
    rw [map_valuationInertia_restrict_eq_of_dvrProlongation_absolute W hW F]
    exact h _ hU

end

end EValuesFactorization
