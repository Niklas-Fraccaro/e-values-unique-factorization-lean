import EValuesFactorization.ActualValueSplitStages
import EValuesFactorization.SplitStageHeightOneIntersection

/-! Height-one localizations and the intersection inside each actual value field. -/

namespace EValuesFactorization

noncomputable section

local notation "k₀" => WideE.AlgebraicComplex

local instance valueDVRField : Field k₀ := inferInstance
local instance valueDVRCoefficientAlgebra : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

private theorem HasActualValueStageTower.exists_noetherian_splitExhaustion
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ T : SplitValueStageExhaustion A, ∀ n, IsNoetherianRing (T.stage n) := by
  letI : Algebra exponentialAlgebra A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let hF := V.factors.factor_geometricallyFactorial
  refine ⟨T.splitExhaustion hF, fun n => ?_⟩
  letI : Algebra.FiniteType k₀ (T.stage n) := T.stage_finiteType hF n
  exact Algebra.FiniteType.isNoetherianRing k₀ (T.stage n)

/-- Every height-one local ring of an actual value ring is a DVR. -/
theorem HasActualValueStageTower.isDVR_at_height_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB)
    (Q : Ideal A) [Q.IsPrime] (hQ : Q.height = 1) : IsDiscreteValuationRing (Localization.AtPrime Q) := by
  obtain ⟨T, hN⟩ := h.exists_noetherian_splitExhaustion
  exact T.isDVR_at_height_one hN Q hQ

/-- Every height-one local ring of any localization of an actual value ring is a DVR. -/
theorem HasActualValueStageTower.localization_isDVR_at_height_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB)
    {S : Type} [CommRing S] [IsDomain S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (Q : Ideal S) [Q.IsPrime] (hQ : Q.height = 1) : IsDiscreteValuationRing (Localization.AtPrime Q) := by
  obtain ⟨T, hN⟩ := h.exists_noetherian_splitExhaustion
  exact T.localization_isDVR_at_height_one hN M Q hQ

/-- The strict value ring satisfies the height-one DVR property after any localization. -/
theorem strictValueLocalization_isDVR_at_height_one
    {S : Type} [CommRing S] [IsDomain S] [Algebra strictNumericalValueAlgebra S]
    (M : Submonoid strictNumericalValueAlgebra) [IsLocalization M S]
    (Q : Ideal S) [Q.IsPrime] (hQ : Q.height = 1) : IsDiscreteValuationRing (Localization.AtPrime Q) :=
  strict_valueStageTower.localization_isDVR_at_height_one M Q hQ

/-- The broad value ring satisfies the height-one DVR property after any localization. -/
theorem wideValueLocalization_isDVR_at_height_one
    {S : Type} [CommRing S] [IsDomain S] [Algebra wideNumericalValueAlgebra S]
    (M : Submonoid wideNumericalValueAlgebra) [IsLocalization M S]
    (Q : Ideal S) [Q.IsPrime] (hQ : Q.height = 1) : IsDiscreteValuationRing (Localization.AtPrime Q) :=
  wide_valueStageTower.localization_isDVR_at_height_one M Q hQ

/-- An actual value ring is the intersection of its height-one local rings in its fraction field. -/
theorem HasActualValueStageTower.mem_fractionRange_iff_height_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB)
    (z : FractionRing A) :
    z ∈ Set.range (algebraMap A (FractionRing A)) ↔
      ∀ (Q : Ideal A) [Q.IsPrime], Q.height = 1 →
        z ∈ Set.range (algebraMap (Localization.AtPrime Q) (FractionRing A)) := by
  obtain ⟨T⟩ := h.splitExhaustion
  exact T.mem_fractionRange_iff_height_one z

end

end EValuesFactorization
