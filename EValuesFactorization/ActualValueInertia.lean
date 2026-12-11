import EValuesFactorization.ActualEtaleFieldConclusions
import EValuesFactorization.NormalizationUnramifiedAtPrime
import EValuesFactorization.PurityFromNormalizations
import EValuesFactorization.ValuationInertiaDvrCriterion
import EValuesFactorization.ValuationInertiaFixedField

/-! The finite tests for the inertia groups at actual value-ring primes. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing
open scoped nonZeroDivisors

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualInertiaCoefficients : Algebra k B := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option synthInstance.maxHeartbeats 150000 in
/-- All prolongations of the height-one valuations in the selected set of
primes of the actual value ring. -/
def HasActualValueStageTower.valuationProlongations
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] (S : Set (PrimeSpectrum E)) :
    Set (ValuationSubring Ω) :=
  { W | ∃ P ∈ S, ∃ hP : P.asIdeal.height = 1,
      letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
        h.isDVR_at_height_one P.asIdeal hP
      W.comap (algebraMap (FractionRing E) Ω) =
        valuationSubringOfFractionRing (Localization.AtPrime P.asIdeal) (FractionRing E) }

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The image of absolute inertia at an actual height-one valuation is
the inertia group at the restriction to any finite Galois subextension. -/
theorem HasActualValueStageTower.map_inertia_of_valuationProlongations
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsGalois (FractionRing E) Ω]
    (S : Set (PrimeSpectrum E)) (F : FiniteGaloisIntermediateField (FractionRing E) Ω)
    {W : ValuationSubring Ω} (hW : W ∈ h.valuationProlongations S) :
    (valuationInertia (K := FractionRing E) W).map
        (AlgEquiv.restrictNormalHom (F := FractionRing E) (K₁ := Ω) F) =
      valuationInertia (K := FractionRing E) (W.comap (algebraMap F Ω)) := by
  obtain ⟨P, _, hP, hW⟩ := hW
  let R := Localization.AtPrime P.asIdeal
  letI : IsDiscreteValuationRing R := h.isDVR_at_height_one P.asIdeal hP
  let i : ℚ →+* ResidueField R :=
    (IsLocalRing.residue R).comp ((algebraMap E R).comp ((algebraMap k E).comp (Rat.castHom k)))
  letI : CharZero (ResidueField R) := charZero_of_injective_ringHom i.injective
  exact map_valuationInertia_restrict_eq_of_dvrProlongation_absolute W hW F

private def isUnramifiedOverPrime {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    (p : Ideal R) : Prop :=
  ∀ Q : PrimeSpectrum D, Q.asIdeal.under R = p → Algebra.IsUnramifiedAt R Q.asIdeal

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- At an actual height-one prime, the triviality of the inertia groups in
a finite Galois extension is unramifiedness at all normalized primes above it. -/
theorem HasActualValueStageTower.forall_trivial_restricted_inertia_iff_unramified_over
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsGalois (FractionRing E) Ω]
    (F : FiniteGaloisIntermediateField (FractionRing E) Ω) (P : PrimeSpectrum E) (hP : P.asIdeal.height = 1) :
    letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) := h.isDVR_at_height_one P.asIdeal hP
    letI : Algebra E F := ((algebraMap (FractionRing E) F).comp (algebraMap E (FractionRing E))).toAlgebra
    (∀ W : ValuationSubring Ω, W.comap (algebraMap (FractionRing E) Ω) =
        valuationSubringOfFractionRing (Localization.AtPrime P.asIdeal) (FractionRing E) →
      valuationInertia (K := FractionRing E) (W.comap (algebraMap F Ω)) = ⊥) ↔
      isUnramifiedOverPrime (D := integralClosure E F) P.asIdeal := by
  let K := FractionRing E
  let p := P.asIdeal
  let R := Localization.AtPrime p
  letI : IsDiscreteValuationRing R := h.isDVR_at_height_one p hP
  letI : Algebra E F := ((algebraMap K F).comp (algebraMap E K)).toAlgebra
  letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower E R F := IsScalarTower.of_algebraMap_eq fun a => by
    change (algebraMap K F) (algebraMap E K a) = (algebraMap K F) (algebraMap R K (algebraMap E R a))
    rw [IsScalarTower.algebraMap_apply E R K]
  let i : ℚ →+* ResidueField R :=
    (IsLocalRing.residue R).comp ((algebraMap E R).comp ((algebraMap k E).comp (Rat.castHom k)))
  letI : CharZero (ResidueField R) := charZero_of_injective_ringHom i.injective
  letI : IsLocalization.Away (1 : E) E :=
    IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
  let hM : Submonoid.powers (1 : E) ≤ E⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
  letI : Module.Finite E (integralClosure E F) := (h.normalization_finite_finitelyPresented hM).1
  have hD := forall_trivial_absoluteInertia_image_iff_unramified_dvrNormalization (R := R) F
  have hT := normalization_unramified_over_iff_localized (A := R) (L := F) p
  refine Iff.trans ?_ (hD.trans (hT.symm.trans ?_))
  · apply forall_congr' fun W => imp_congr_right fun hW => ?_
    rw [map_valuationInertia_restrict_eq_of_dvrProlongation_absolute W hW F]
  · constructor
    · intro h Q hQ
      letI : Q.asIdeal.LiesOver p := ⟨hQ.symm⟩
      exact h Q.asIdeal
    · intro h q _ _
      exact h ⟨q, inferInstance⟩ (Ideal.over_def q p).symm

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- The finite normalizations that are unramified in height one determine
the fixed field of closed normal inertia over the original value ring. -/
theorem HasActualValueStageTower.fixedField_all_heightOneInertia_eq_bot_of_normalDomainPurity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsGalois (FractionRing E) Ω]
    (hNormalizeEtale : HeightOnePurityForFiniteNormalDomains E)
    (hUnits : ∀ u : Eˣ, WideE.IsAlgebraicScalarExp ((u : E) : ℂ)) :
    IntermediateField.fixedField
      (closedValuationInertia (K := FractionRing E) (h.valuationProlongations (Ω := Ω) Set.univ)) = ⊥ := by
  let K := FractionRing E
  let W := h.valuationProlongations (Ω := Ω) Set.univ
  apply fixedField_closedValuationInertia_eq_of_finite_trivial_inertia W ⊥
  · intro F w hw
    exact h.map_inertia_of_valuationProlongations Set.univ F hw
  · intro F
    constructor
    · intro hF w _
      apply bot_unique
      intro σ _
      rw [Subgroup.mem_bot]
      apply AlgEquiv.ext
      intro x
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hF x.property)
      have ha' : algebraMap K F a = x := Subtype.ext ha
      rw [← ha', σ.commutes]
      rfl
    · intro hF
      letI : Algebra E F := ((algebraMap K F).comp (algebraMap E K)).toAlgebra
      letI : IsScalarTower E K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      letI : IsLocalization.Away (1 : E) E :=
        IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
      let hM : Submonoid.powers (1 : E) ≤ E⁰ :=
        powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
      let D := integralClosure E F
      letI : Algebra E D := D.algebra
      letI : Module.Finite E D := (h.normalization_finite_finitelyPresented hM).1
      have hUnram (Q : PrimeSpectrum D) (hQ : Q.asIdeal.height = 1) : Algebra.IsUnramifiedAt E Q.asIdeal := by
        let P := PrimeSpectrum.comap (algebraMap E D) Q
        have hP : P.asIdeal.height = 1 := (h.normalization_height_eq hM Q.asIdeal).symm.trans hQ
        refine (h.forall_trivial_restricted_inertia_iff_unramified_over F P hP).mp ?_ Q rfl
        intro w hw
        exact hF w ⟨P, Set.mem_univ _, hP, hw⟩
      have hEtale := (normalization_etale_iff_heightOne_of_heightOnePurity (L := F) hNormalizeEtale).mpr hUnram
      have hBij := h.fractionExtension_bijective_of_etale_normalization hUnits hEtale
      intro x hx
      obtain ⟨a, ha⟩ := hBij.surjective (⟨x, hx⟩ : F)
      exact IntermediateField.mem_bot.mpr ⟨a, congrArg Subtype.val ha⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Under finite-stage purity, closed normal inertia at all height-one
primes of either actual value ring has fixed field equal to the base field. -/
theorem HasActualValueStageTower.fixedField_all_heightOneInertia_eq_bot_of_purity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsGalois (FractionRing E) Ω]
    (hPurity : SmoothValueStageHeightOnePurity)
    (hUnits : ∀ u : Eˣ, WideE.IsAlgebraicScalarExp ((u : E) : ℂ)) :
    IntermediateField.fixedField
      (closedValuationInertia (K := FractionRing E) (h.valuationProlongations (Ω := Ω) Set.univ)) = ⊥ := by
  apply h.fixedField_all_heightOneInertia_eq_bot_of_normalDomainPurity (Ω := Ω) _ hUnits
  apply heightOnePurityForFiniteNormalDomains_of_normalizations E
  intro F _ _ _
  letI : Algebra E F := ((algebraMap (FractionRing E) F).comp (algebraMap E (FractionRing E))).toAlgebra
  intro hUnram
  letI : IsLocalization.Away (1 : E) E :=
    IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
  let hM : Submonoid.powers (1 : E) ≤ E⁰ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
  exact (h.normalization_etale_iff_heightOne_of_purity (S := E) (L := F) hPurity hM).mpr hUnram

end

end EValuesFactorization
