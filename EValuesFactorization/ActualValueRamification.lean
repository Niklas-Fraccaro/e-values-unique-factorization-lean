import EValuesFactorization.ActualValueNormalization
import EValuesFactorization.NormalizationGoingDown
import EValuesFactorization.RamificationResidueField
import EValuesFactorization.ValuationCenters

/-! Height and the normalized index at prime pairs of the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex

local instance valueRamificationField : Field k₀ := inferInstance

section Actual

variable {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} [Countable E]
  (h : HasActualValueStageTower E hB)
  {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
  (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L] [Algebra S L]
  [IsScalarTower S (FractionRing S) L] [FiniteDimensional (FractionRing S) L]

local notation "D" => integralClosure S L
attribute [local instance 4000] Algebra.toSMul Algebra.toModule

include h hM in
set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Every upper prime has the height of its contraction in the actual localized value ring. -/
theorem HasActualValueStageTower.normalization_height_eq
    (q : Ideal D) [q.IsPrime] : q.height = (q.under S).height := by
  letI : CharZero S := charZero_of_injective_algebraMap (IsLocalization.injective _ hM)
  letI : CharZero (FractionRing S) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S))
  letI : IsIntegrallyClosed S := h.localization_isIntegrallyClosed M hM
  exact EValuesFactorization.normalization_height_eq (K := FractionRing S) q

omit [Countable E] in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- At any height-one prime pair, the upper valuation of a lower uniformizer is one
exactly when the finite normalization is unramified at the upper prime. -/
theorem HasActualValueStageTower.normalization_isUnramifiedAt_iff_addVal
    [Module.Finite S D] (p : Ideal S) [p.IsPrime] (hp : p.height = 1)
    (q : Ideal D) [q.IsPrime] [q.LiesOver p] (π : Localization.AtPrime p)
    (hπ : Irreducible π) :
    letI : IsDiscreteValuationRing (Localization.AtPrime p) := h.localization_isDVR_at_height_one M p hp
    letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
      EValuesFactorization.normalization_isDVR_liesOver (K := FractionRing S) p q hp
    Algebra.IsUnramifiedAt S q ↔ IsDiscreteValuationRing.addVal (Localization.AtPrime q)
      (Localization.localRingHom p q (algebraMap S D) Ideal.LiesOver.over π) = 1 := by
  letI : IsDiscreteValuationRing (Localization.AtPrime p) := h.localization_isDVR_at_height_one M p hp
  letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    EValuesFactorization.normalization_isDVR_liesOver (K := FractionRing S) p q hp
  let qmap : ℚ →+* p.ResidueField :=
    (algebraMap S p.ResidueField).comp
      ((algebraMap E S).comp ((algebraMap k₀ E).comp (Rat.castHom k₀)))
  letI : CharZero p.ResidueField := charZero_of_injective_ringHom qmap.injective
  exact isUnramifiedAt_iff_addVal_uniformizer_of_integral
    (normalization_algebraMap_injective (K := FractionRing S)) p q hπ

/-- The normalized ramification index at every prime pair over height one is one. -/
def HasActualValueStageTower.NormalizationIndicesOne [Module.Finite S D] : Prop :=
  ∀ (P : PrimeSpectrum S) (hp : P.asIdeal.height = 1) (Q : PrimeSpectrum D)
    [Q.asIdeal.LiesOver P.asIdeal] (π : Localization.AtPrime P.asIdeal), Irreducible π →
    letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
      h.localization_isDVR_at_height_one M P.asIdeal hp
    letI : IsDiscreteValuationRing (Localization.AtPrime Q.asIdeal) :=
      EValuesFactorization.normalization_isDVR_liesOver (K := FractionRing S) P.asIdeal Q.asIdeal hp
    IsDiscreteValuationRing.addVal (Localization.AtPrime Q.asIdeal)
      (Localization.localRingHom P.asIdeal Q.asIdeal (algebraMap S D) Ideal.LiesOver.over π) = 1

include hM in
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Testing unramifiedness on upper height-one primes is equivalent to testing
the normalized index at each pair above a lower height-one prime. -/
theorem HasActualValueStageTower.normalization_heightOne_unramified_iff_indices_one
    [Module.Finite S D] :
    (∀ Q : PrimeSpectrum D, Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt S Q.asIdeal) ↔
      h.NormalizationIndicesOne (S := S) (M := M) (L := L) := by
  constructor
  · intro hUnram P hp Q _ π hπ
    have hQ : Q.asIdeal.height = 1 := height_one_of_liesOver_integral
      (normalization_algebraMap_injective (K := FractionRing S)) P.asIdeal Q.asIdeal hp
    exact (h.normalization_isUnramifiedAt_iff_addVal (M := M) P.asIdeal hp Q.asIdeal π hπ).mp (hUnram Q hQ)
  · intro hIndex Q hQ
    let P := PrimeSpectrum.comap (algebraMap S D) Q
    letI : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
    have hp : P.asIdeal.height = 1 := (h.normalization_height_eq hM Q.asIdeal).symm.trans hQ
    letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
      h.localization_isDVR_at_height_one M P.asIdeal hp
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_prime (Localization.AtPrime P.asIdeal)
    exact (h.normalization_isUnramifiedAt_iff_addVal (M := M) P.asIdeal hp Q.asIdeal π hπ.irreducible).mpr
      (hIndex P hp Q π hπ.irreducible)

end Actual

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Every prolongation of a height-one valuation on an actual localized value
field is represented by a prime of its finite normalization in that field. -/
theorem HasActualValueStageTower.normalization_represents_valuationProlongation
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} [Countable E]
    (h : HasActualValueStageTower E hB) {S : Type} [CommRing S] [IsDomain S] [Algebra E S]
    {M : Submonoid E} [IsLocalization M S] (hM : M ≤ E⁰)
    {L : Type} [Field L] [Algebra (FractionRing S) L] [FiniteDimensional (FractionRing S) L]
    (p : Ideal S) [p.IsPrime] (hp : p.height = 1) (W : ValuationSubring L) :
    letI : IsDiscreteValuationRing (Localization.AtPrime p) := h.localization_isDVR_at_height_one M p hp
    W.comap (algebraMap (FractionRing S) L) =
        valuationSubringOfFractionRing (Localization.AtPrime p) (FractionRing S) →
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsFractionRing (integralClosure S L) L :=
      integralClosure.isFractionRing_of_finite_extension (A := S) (FractionRing S) L
    ∃ (q : Ideal (integralClosure S L)) (_ : q.IsPrime), q.LiesOver p ∧
      letI : Algebra (Localization.AtPrime q) L := fractionFieldAlgebraAtPrime q
      (W : Set L) = Set.range (algebraMap (Localization.AtPrime q) L) := by
  letI : IsDiscreteValuationRing (Localization.AtPrime p) := h.localization_isDVR_at_height_one M p hp
  letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
  letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFractionRing (integralClosure S L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := S) (FractionRing S) L
  letI : Module.Finite S (integralClosure S L) := (h.normalization_finite_finitelyPresented hM).1
  exact valuationProlongation_eq_localizedNormalization p hp W

end

end EValuesFactorization
