import EValuesFactorization.ActualStagePurity
import EValuesFactorization.ActualValueEtaleCriterion
import EValuesFactorization.ActualValueInertia

/-! Purity for finite normalizations of the original value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance actualUnlocalizedPurityCoefficients : Algebra k B := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- The finite normalization of either original value ring is étale
exactly when it is unramified at every height-one prime. -/
theorem HasActualValueStageTower.normalization_etale_iff_heightOne
    {E : Subalgebra k ℂ} {hB : B ≤ E}
    (h : HasActualValueStageTower E hB)
    {L : Type} [Field L] [Algebra (FractionRing E) L] [FiniteDimensional (FractionRing E) L] :
    letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
    Algebra.Etale E (integralClosure E L) ↔ ∀ Q : PrimeSpectrum (integralClosure E L),
      Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt E Q.asIdeal := by
  letI : Algebra B E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
  letI : IsScalarTower E (FractionRing E) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero (FractionRing E) := charZero_of_injective_algebraMap
    (IsFractionRing.injective E (FractionRing E))
  letI : Algebra.IsSeparable (FractionRing E) L := Algebra.IsSeparable.of_integral _ _
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let hF := V.factors.factor_geometricallyFactorial
  let U := T.splitExhaustion hF
  have hNoeth (i : ℕ) : IsNoetherianRing (U.stage i) := by
    letI : Algebra.FiniteType k (T.stage i) := T.stage_finiteType hF i
    exact Algebra.FiniteType.isNoetherianRing k (T.stage i)
  refine normalization_etale_iff_heightOne_of_flat_exhaustion (L := L)
    U.stage U.monotone U.cover hNoeth U.factorial (fun i => (U.faithfullyFlat i).toFlat)
    (fun hij => (U.transition_faithfullyFlat _ _ hij).toFlat) ?_ ?_
  · intro i j hij N _ _ _ _ _
    obtain ⟨c, _, hc, _⟩ := T.exists_splitChart hF hij (U.monotone hij)
    exact @SplitValueStageChart.isIntegrallyClosed_baseChange E N _ (U.stage i) (U.stage j)
      (U.monotone hij) c hc _ _ _ (inferInstance : Algebra (U.stage i) N)
  · exact T.stage_heightOnePurity

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A proper finite extension of either original value field ramifies
at a height-one prime of the normalization. -/
theorem HasActualValueStageTower.exists_ramified_heightOne_of_proper_extension
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {L : Type} [Field L] [Algebra (FractionRing E) L] [FiniteDimensional (FractionRing E) L]
    (hUnits : ∀ u : Eˣ, WideE.IsAlgebraicScalarExp ((u : E) : ℂ))
    (hProper : ¬ Function.Bijective (algebraMap (FractionRing E) L)) :
    letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
    ∃ Q : PrimeSpectrum (integralClosure E L),
      Q.asIdeal.height = 1 ∧ ¬ Algebra.IsUnramifiedAt E Q.asIdeal := by
  classical
  letI : Algebra E L := ((algebraMap (FractionRing E) L).comp (algebraMap E (FractionRing E))).toAlgebra
  by_contra hNo
  apply hProper (h.fractionExtension_bijective_of_etale_normalization hUnits ?_)
  apply (h.normalization_etale_iff_heightOne (L := L)).mpr
  intro Q hQ
  by_contra hn
  exact hNo ⟨Q, hQ, hn⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- For either original value ring, closed normal inertia at all height-one
primes has fixed field equal to the base field. -/
theorem HasActualValueStageTower.fixedField_all_heightOneInertia_eq_bot
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {Ω : Type} [Field Ω] [Algebra (FractionRing E) Ω] [IsGalois (FractionRing E) Ω]
    (hUnits : ∀ u : Eˣ, WideE.IsAlgebraicScalarExp ((u : E) : ℂ)) :
    IntermediateField.fixedField
      (closedValuationInertia (K := FractionRing E) (h.valuationProlongations (Ω := Ω) Set.univ)) = ⊥ :=
  h.fixedField_all_heightOneInertia_eq_bot_of_normalDomainPurity (Ω := Ω)
    (heightOnePurityForFiniteNormalDomains_of_normalizations E
      (fun F _ _ _ hOne => (h.normalization_etale_iff_heightOne (L := F)).mpr hOne)) hUnits

end

end EValuesFactorization
