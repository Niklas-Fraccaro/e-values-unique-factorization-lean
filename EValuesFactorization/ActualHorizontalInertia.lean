import EValuesFactorization.ActualHorizontalClassification
import EValuesFactorization.ActualValueInertia
import EValuesFactorization.ScalarClosureCompositum

/-! The fixed field of horizontal inertia at the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualHorizontalInertiaCoefficients : Algebra k B := exponentialAlgebra.algebra
local instance actualHorizontalInertiaGroundClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

private def isHorizontallyUnramifiedInHeightOne
    {K R : Type} [CommRing K] [CommRing R] (i : K →+* R)
    (D : Type) [CommRing D] [Algebra R D] : Prop :=
  ∀ Q : PrimeSpectrum D, Q.asIdeal.height = 1 →
    (Q.asIdeal.comap (algebraMap R D)).comap i = ⊥ → Algebra.IsUnramifiedAt R Q.asIdeal

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- In a finite Galois subextension, horizontal inertia is trivial exactly
when the normalization is unramified at its horizontal height-one primes. -/
theorem HasActualValueStageTower.horizontal_trivial_inertia_iff_unramified
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsGalois (FractionRing E) Ω]
    (J : FiniteGaloisIntermediateField (FractionRing E) Ω) :
    let F := FractionRing E
    let i := (Subalgebra.inclusion hB).toRingHom
    let W := h.valuationProlongations (Ω := Ω) {P | P.asIdeal.comap i = ⊥}
    letI : Algebra E J := ((algebraMap F J).comp (algebraMap E F)).toAlgebra
    let D := integralClosure E J
    letI : Algebra E D := D.algebra
    (∀ w ∈ W, valuationInertia (K := F) (w.comap (algebraMap J Ω)) = ⊥) ↔
      isHorizontallyUnramifiedInHeightOne i D := by
  let F := FractionRing E
  let i := (Subalgebra.inclusion hB).toRingHom
  let S : Set (PrimeSpectrum E) := {P | P.asIdeal.comap i = ⊥}
  let W := h.valuationProlongations (Ω := Ω) S
  letI : Algebra E J := ((algebraMap F J).comp (algebraMap E F)).toAlgebra
  letI : IsScalarTower E F J := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsLocalization.Away (1 : E) E :=
    IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
  let hOne : Submonoid.powers (1 : E) ≤ E⁰ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
  let D := integralClosure E J
  letI : Algebra E D := D.algebra
  constructor
  · intro ht Q hQ hQhor
    let P := PrimeSpectrum.comap (algebraMap E D) Q
    have hP : P.asIdeal.height = 1 := (h.normalization_height_eq hOne Q.asIdeal).symm.trans hQ
    refine (h.forall_trivial_restricted_inertia_iff_unramified_over J P hP).mp ?_ Q rfl
    intro w hw
    exact ht w ⟨P, hQhor, hP, hw⟩
  · intro hu w hw
    obtain ⟨P, hPhor, hP, hw⟩ := hw
    refine (h.forall_trivial_restricted_inertia_iff_unramified_over J P hP).mpr ?_ w hw
    intro Q hQ
    have hHeight := h.normalization_height_eq hOne Q.asIdeal
    change Q.asIdeal.height = (Q.asIdeal.under E).height at hHeight
    exact hu Q (by rw [hHeight, hQ, hP]) (by
      change (Q.asIdeal.under E).comap i = ⊥
      rw [hQ]
      exact hPhor)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- Under purity of the scalar localization, the fixed field of closed normal horizontal
inertia is the compositum with the algebraic closure of the scalar field. -/
theorem HasActualValueStageTower.fixedField_horizontalInertia_eq_scalarCompositum_of_scalarPurity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsAlgClosed Ω] [IsGalois (FractionRing E) Ω]
    (hPurity : HeightOnePurityForFiniteNormalDomains
      (Localization (scalarDenominators (Subalgebra.inclusion hB).toRingHom)))
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let F := FractionRing E
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    letI : Algebra K F := (valueFractionScalarMap (Subalgebra.inclusion_injective hB)).toAlgebra
    letI : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
    IntermediateField.fixedField
      (closedValuationInertia (K := F) (h.valuationProlongations (Ω := Ω) {P | P.asIdeal.comap i = ⊥})) =
      IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω) := by
  let F := FractionRing E
  let K := FractionRing B
  let i := (Subalgebra.inclusion hB).toRingHom
  let hf : Function.Injective i := Subalgebra.inclusion_injective hB
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  letI : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  letI : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S : Set (PrimeSpectrum E) := {P | P.asIdeal.comap i = ⊥}
  let W := h.valuationProlongations (Ω := Ω) S
  let M := IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)
  letI : IsGalois F M := isGalois_adjoin_algebraicClosure
  have hRat : ∃ ι : Type, Nonempty (FractionRing (MvPolynomial ι K) ≃ₐ[K] F) := by
    letI : Algebra B E := i.toAlgebra
    letI : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨_, _, V, _⟩ := h
    obtain ⟨ι, _, hx, hTop, _⟩ := V.exists_pureLaurentFractionCoordinates hf
    exact ⟨ι, ⟨hx.aevalEquivField.trans
      ((IntermediateField.equivOfEq hTop).trans IntermediateField.topEquiv)⟩⟩
  obtain ⟨ι, ⟨e⟩⟩ := hRat
  have hSurj (J : FiniteGaloisIntermediateField F Ω) w (hw : w ∈ W) :=
    h.map_inertia_of_valuationProlongations S J hw
  have hTest (J : FiniteGaloisIntermediateField F Ω) :
      letI : Algebra K J := ((algebraMap F J).comp (algebraMap K F)).toAlgebra
      (∀ w ∈ W, valuationInertia (K := F) (w.comap (algebraMap J Ω)) = ⊥) ↔
        FiniteDimensional K (algebraicClosure K J) ∧
        IntermediateField.adjoin F (algebraicClosure K J : Set J) = ⊤ :=
    (h.horizontal_trivial_inertia_iff_unramified J).trans
      (h.horizontal_unramified_iff_scalarCompositum_of_scalarPurity hPurity hUnits)
  apply fixedField_closedValuationInertia_eq_of_finite_trivial_inertia W M hSurj
  intro J
  constructor
  · intro hJ
    obtain ⟨C, _, hC⟩ := exists_finiteGalois_scalarCompositum_of_le_adjoin_algebraicClosure
      J.toIntermediateField hJ
    let D := IntermediateField.adjoin F (C.toIntermediateField : Set Ω)
    obtain ⟨hFin, hGal⟩ := finiteDimensional_isGalois_adjoin_scalarField
      (F := F) C.toIntermediateField
    letI : FiniteDimensional F D := hFin
    letI : IsGalois F D := hGal
    let T : FiniteGaloisIntermediateField F Ω := ⟨D⟩
    have hT := (hTest T).mpr (finiteDimensional_and_adjoin_algebraicClosure_of_scalarCompositum
      e C.toIntermediateField)
    apply (le_fixedField_closedValuationInertia_iff_trivial_inertia W J (hSurj J)).mp
    exact hC.trans ((le_fixedField_closedValuationInertia_iff_trivial_inertia W T (hSurj T)).mpr hT)
  · intro hJ
    letI : Algebra K J := ((algebraMap F J).comp (algebraMap K F)).toAlgebra
    letI : IsScalarTower K F J := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact le_adjoin_algebraicClosure_of_generated J.toIntermediateField ((hTest J).mp hJ).2

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- Smooth finite-stage purity gives the fixed field of horizontal inertia. -/
theorem HasActualValueStageTower.fixedField_horizontalInertia_eq_scalarCompositum_of_purity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsAlgClosed Ω] [IsGalois (FractionRing E) Ω]
    (hPurity : SmoothValueStageHeightOnePurity)
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let F := FractionRing E
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    letI : Algebra K F := (valueFractionScalarMap (Subalgebra.inclusion_injective hB)).toAlgebra
    letI : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
    IntermediateField.fixedField
      (closedValuationInertia (K := F) (h.valuationProlongations (Ω := Ω) {P | P.asIdeal.comap i = ⊥})) =
      IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω) :=
  h.fixedField_horizontalInertia_eq_scalarCompositum_of_scalarPurity (Ω := Ω)
    (h.scalarLocalization_heightOnePurity_of_purity hPurity) hUnits

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- The two fixed-field equations for closed normal inertia at all
height-one primes and at the horizontal height-one primes. -/
def HasActualValueStageTower.HeightOneInertiaFixedFieldEquations
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] : Prop :=
  let F := FractionRing E
  let K := FractionRing B
  let i := (Subalgebra.inclusion hB).toRingHom
  letI : Algebra K F := (valueFractionScalarMap (Subalgebra.inclusion_injective hB)).toAlgebra
  letI : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  IntermediateField.fixedField
      (closedValuationInertia (K := F) (h.valuationProlongations (Ω := Ω) Set.univ)) = ⊥ ∧
    IntermediateField.fixedField
      (closedValuationInertia (K := F) (h.valuationProlongations (Ω := Ω) {P | P.asIdeal.comap i = ⊥})) =
      IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Both inertia fixed-field equations follow from finite-stage purity
and the description of the units in the actual value ring. -/
theorem HasActualValueStageTower.heightOneInertiaFixedFields_of_purity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsAlgClosed Ω] [IsGalois (FractionRing E) Ω]
    (hPurity : SmoothValueStageHeightOnePurity)
    (hUnits : ∀ u : Eˣ, WideE.IsAlgebraicScalarExp ((u : E) : ℂ)) :
    h.HeightOneInertiaFixedFieldEquations (Ω := Ω) := by
  refine ⟨h.fixedField_all_heightOneInertia_eq_bot_of_purity (Ω := Ω) hPurity hUnits,
    h.fixedField_horizontalInertia_eq_scalarCompositum_of_purity (Ω := Ω) hPurity ?_⟩
  intro u
  exact ⟨⟨(u : E), scalarExp_mem_exponentialAlgebra (hUnits u)⟩, Subtype.ext rfl⟩

local instance valueFractionAlgebraicClosureGalois (E : Subalgebra k ℂ) :
    IsGalois (FractionRing E) (AlgebraicClosure (FractionRing E)) :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

set_option synthInstance.maxHeartbeats 155000 in
/-- Equation (10) for the strict value field, under finite-stage purity. -/
theorem strict_heightOneInertiaFixedFields_of_purity
    (hPurity : SmoothValueStageHeightOnePurity) :
    strict_valueStageTower.HeightOneInertiaFixedFieldEquations
      (Ω := AlgebraicClosure (FractionRing strictNumericalValueAlgebra)) := by
  letI : Countable strictNumericalValueAlgebra := strictValueSubring_countable
  exact strict_valueStageTower.heightOneInertiaFixedFields_of_purity
    (Ω := AlgebraicClosure (FractionRing strictNumericalValueAlgebra)) hPurity
    (fun u => (WideE.isUnit_strictEValueSubring_iff_algebraicScalarExp
      (u : strictNumericalValueAlgebra)).mp u.isUnit)

set_option synthInstance.maxHeartbeats 155000 in
/-- Equation (10) for the broad value field, under finite-stage purity. -/
theorem wide_heightOneInertiaFixedFields_of_purity
    (hPurity : SmoothValueStageHeightOnePurity) :
    wide_valueStageTower.HeightOneInertiaFixedFieldEquations
      (Ω := AlgebraicClosure (FractionRing wideNumericalValueAlgebra)) := by
  letI : Countable wideNumericalValueAlgebra := wideValueSubring_countable
  exact wide_valueStageTower.heightOneInertiaFixedFields_of_purity
    (Ω := AlgebraicClosure (FractionRing wideNumericalValueAlgebra)) hPurity
    (fun u => (WideE.isUnit_valueSubring_iff_algebraicScalarExp
      (u : wideNumericalValueAlgebra)).mp u.isUnit)

end

end EValuesFactorization
