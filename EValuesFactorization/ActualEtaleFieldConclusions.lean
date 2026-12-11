import EValuesFactorization.ActualScalarEtaleClassification
import EValuesFactorization.ActualValueEtaleCriterion
import EValuesFactorization.ActualValueEtaleSplitting
import EValuesFactorization.EtaleTriviality
import EValuesFactorization.ScalarNormalizationCompositum

/-! Field consequences of the étale classification on the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped nonZeroDivisors

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance etaleFieldConclusionCoefficients : Algebra k B := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A finite extension of the actual value field with étale normalization
has bijective structure map. -/
theorem HasActualValueStageTower.fractionExtension_bijective_of_etale_normalization
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hUnits : ∀ u : Eˣ, IsAlgebraicScalarExp ((u : E) : ℂ))
    {L : Type} [Field L] [Algebra (FractionRing E) L] [FiniteDimensional (FractionRing E) L] :
    letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
    Algebra.Etale E (integralClosure E L) → Function.Bijective (algebraMap (FractionRing E) L) := by
  let F := FractionRing E
  letI : Algebra E L := ((algebraMap F L).comp (algebraMap E F)).toAlgebra
  letI : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsLocalization.Away (1 : E) E :=
    IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
  let hM : Submonoid.powers (1 : E) ≤ E⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
  letI : Module.Finite E (integralClosure E L) :=
    (h.normalization_finite_finitelyPresented (S := E) (L := L) hM).1
  intro hEtale
  letI : Algebra.Etale E (integralClosure E L) := hEtale
  obtain ⟨q, ⟨e⟩⟩ := h.finiteEtale_split hUnits (integralClosure E L)
  exact fractionExtension_bijective_of_split_normalization E F L e

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Under finite-stage purity, a proper finite extension of either actual
value field ramifies at a height-one prime of the normalization. -/
theorem HasActualValueStageTower.exists_heightOne_ramification_of_proper_extension
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hPurity : SmoothValueStageHeightOnePurity)
    (hUnits : ∀ u : Eˣ, IsAlgebraicScalarExp ((u : E) : ℂ))
    {L : Type} [Field L] [Algebra (FractionRing E) L] [FiniteDimensional (FractionRing E) L]
    (hProper : ¬ Function.Bijective (algebraMap (FractionRing E) L)) :
    letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
    ∃ Q : PrimeSpectrum (integralClosure E L), Q.asIdeal.height = 1 ∧ ¬ Algebra.IsUnramifiedAt E Q.asIdeal := by
  classical
  letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
  letI : IsLocalization.Away (1 : E) E :=
    IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
  let hM : Submonoid.powers (1 : E) ≤ E⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
  by_contra hNo
  have hUnram (Q : PrimeSpectrum (integralClosure E L)) (hQ : Q.asIdeal.height = 1) :
      Algebra.IsUnramifiedAt E Q.asIdeal := by
    by_contra hn
    exact hNo ⟨Q, hQ, hn⟩
  have hEtale := (h.normalization_etale_iff_heightOne_of_purity (S := E) (L := L) hPurity hM).mpr hUnram
  exact hProper (h.fractionExtension_bijective_of_etale_normalization hUnits hEtale)

/-- An étale finite normalization on a base admitting scalar models gives
an embedded finite scalar field and the compositum with the original field. -/
theorem HasScalarEtaleModels.exists_scalarCompositum_of_etale_normalization
    {K R L : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Field L] [Algebra (FractionRing R) L] [Algebra R L] [IsScalarTower R (FractionRing R) L]
    [Algebra K L] [IsScalarTower K R L] [FiniteDimensional (FractionRing R) L]
    [Module.Finite R (integralClosure R L)] [Algebra.Etale R (integralClosure R L)]
    (h : HasScalarEtaleModels K R) :
    ∃ C : IntermediateField K L, FiniteDimensional K C ∧
      IntermediateField.adjoin (FractionRing R) (C : Set L) = ⊤ := by
  obtain ⟨T, ring, scalars, finite, _, ⟨e⟩⟩ := h (integralClosure R L)
  letI : CommRing T := ring
  letI : Algebra K T := scalars
  letI : Module.Finite K T := finite
  letI : IsFractionRing (integralClosure R L) L :=
    integralClosure.isFractionRing_of_finite_extension (FractionRing R) L
  exact exists_scalarCompositum_of_scalarNormalization e

end

end EValuesFactorization
