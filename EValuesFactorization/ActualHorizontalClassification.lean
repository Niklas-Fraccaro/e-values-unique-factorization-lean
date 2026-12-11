import EValuesFactorization.FractionRingScalarCompositumTransport
import EValuesFactorization.ActualScalarNormalization
import EValuesFactorization.HorizontalNormalization

/-! The horizontal unramifiedness criterion in the original value fields. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualHorizontalCoefficients : Algebra k B := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- Under purity of the scalar localization, a finite extension of the original value
field is horizontally unramified exactly when it is a scalar compositum.
The embedded scalar field is its relative algebraic closure of the scalars. -/
theorem HasActualValueStageTower.horizontal_unramified_iff_scalarCompositum_of_scalarPurity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hPurity : HeightOnePurityForFiniteNormalDomains
      (Localization (scalarDenominators (Subalgebra.inclusion hB).toRingHom)))
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E))
    {L : Type} [Field L] [Algebra (FractionRing E) L] [FiniteDimensional (FractionRing E) L] :
    let F := FractionRing E
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    letI : Algebra E L := ((algebraMap F L).comp (algebraMap E F)).toAlgebra
    letI : Algebra K F := (valueFractionScalarMap (Subalgebra.inclusion_injective hB)).toAlgebra
    letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    (∀ Q : PrimeSpectrum (integralClosure E L), Q.asIdeal.height = 1 →
      (Q.asIdeal.comap (algebraMap E (integralClosure E L))).comap i = ⊥ →
      Algebra.IsUnramifiedAt E Q.asIdeal) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ := by
  let F := FractionRing E
  let K := FractionRing B
  let i := (Subalgebra.inclusion hB).toRingHom
  let hf : Function.Injective i := Subalgebra.inclusion_injective hB
  let M := scalarDenominators i
  let R := Localization M
  letI : Algebra E L := ((algebraMap F L).comp (algebraMap E F)).toAlgebra
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  let hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors hf
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  letI : Algebra R F := IsLocalization.localizationAlgebraOfSubmonoidLe R F M E⁰ hM
  letI : IsScalarTower E R F := IsLocalization.localization_isScalarTower_of_submonoid_le R F M E⁰ hM
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R F
  letI : Algebra K R := (scalarFieldMap i).toAlgebra
  letI : IsScalarTower K R F := IsScalarTower.of_algebraMap_eq fun t => by
    have ht : algebraMap K F = (algebraMap R F).comp (algebraMap K R) := by
      apply IsFractionRing.ringHom_ext (A := B)
      intro b
      change valueFractionScalarMap hf (algebraMap B K b) =
        algebraMap R F (scalarFieldMap i (algebraMap B K b))
      rw [valueFractionScalarMap_algebraMap, scalarFieldMap_algebraMap, ← IsScalarTower.algebraMap_apply E R F]
    exact RingHom.congr_fun ht t
  letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  letI : IsScalarTower E R L := IsScalarTower.of_algebraMap_eq fun a => by
    change (algebraMap F L) (algebraMap E F a) = (algebraMap F L) (algebraMap R F (algebraMap E R a))
    rw [← IsScalarTower.algebraMap_apply E R F]
  letI : IsLocalization.Away (1 : E) E :=
    IsLocalization.away_of_isUnit_of_bijective E isUnit_one (Equiv.refl E).bijective
  let hOne : Submonoid.powers (1 : E) ≤ E⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero
  letI : Module.Finite E (integralClosure E L) := (h.normalization_finite_finitelyPresented hOne).1
  exact (horizontalNormalization_unramified_iff (A := R) (L := L) i).trans
    (scalarCompositum_iff_unramified_of_isFractionRing
      (K := K) (R := R) (F := F) (L := L)
      (h.scalarNormalization_unramified_iff_scalarCompositum_of_scalarPurity hPurity hUnits))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- Smooth finite-stage purity gives the horizontal unramifiedness criterion
for scalar composita in the original value fields. -/
theorem HasActualValueStageTower.horizontal_unramified_iff_scalarCompositum_of_purity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hPurity : SmoothValueStageHeightOnePurity)
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E))
    {L : Type} [Field L] [Algebra (FractionRing E) L] [FiniteDimensional (FractionRing E) L] :
    let F := FractionRing E
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    letI : Algebra E L := ((algebraMap F L).comp (algebraMap E F)).toAlgebra
    letI : Algebra K F := (valueFractionScalarMap (Subalgebra.inclusion_injective hB)).toAlgebra
    letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    (∀ Q : PrimeSpectrum (integralClosure E L), Q.asIdeal.height = 1 →
      (Q.asIdeal.comap (algebraMap E (integralClosure E L))).comap i = ⊥ →
      Algebra.IsUnramifiedAt E Q.asIdeal) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ :=
  h.horizontal_unramified_iff_scalarCompositum_of_scalarPurity
    (h.scalarLocalization_heightOnePurity_of_purity hPurity) hUnits (L := L)

end

end EValuesFactorization
