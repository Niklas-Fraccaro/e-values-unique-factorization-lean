import EValuesFactorization.ActualValueDVR
import Mathlib.FieldTheory.KummerPolynomial

/-! The height-one prime and nonsquare in the quadratic example over an actual value field. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

local instance valueQuadraticField : Field k₀ := inferInstance
local instance valueQuadraticScalars : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private theorem HasActualValueStageTower.exists_initial_splitExhaustion
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ T : SplitValueStageExhaustion A, (∀ n, IsNoetherianRing (T.stage n)) ∧
      ((T.initial (LaurentPolynomial.T 1) : A) : ℂ) = Complex.exp 1 := by
  letI : Algebra exponentialAlgebra A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let hF := V.factors.factor_geometricallyFactorial
  refine ⟨T.splitExhaustion hF, fun n => ?_, ?_⟩
  · letI : Algebra.FiniteType k₀ (T.stage n) := T.stage_finiteType hF n
    exact Algebra.FiniteType.isNoetherianRing k₀ (T.stage n)
  · exact (congrArg (fun z : A => (z : ℂ)) T.initialEquiv_T_one).trans
      (congrArg (fun z : A => (z : ℂ)) (V.chart.commutes (exponentialValue 1)))

/-- The value `exp(1) - 1` is a uniformizer at a height-one prime of the actual value ring. -/
theorem HasActualValueStageTower.exists_height_one_prime_exp_one_sub_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A), (x : ℂ) = Complex.exp 1 - 1 ∧ Q.asIdeal.height = 1 ∧
      Irreducible (algebraMap A (Localization.AtPrime Q.asIdeal) x) := by
  obtain ⟨T, hN, hT⟩ := h.exists_initial_splitExhaustion
  let t : LaurentPolynomial k₀ := LaurentPolynomial.T 1 - 1
  let p := T.initial t
  have hp : Prime p := by
    letI : UniqueFactorizationMonoid (T.stage 0) := T.factorial 0
    have ht : Irreducible t := by simpa [t] using (laurentPrime_T_sub_C (1 : k₀ˣ)).irreducible
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp ((MulEquiv.irreducible_iff T.initial.toMulEquiv).mpr ht)
  obtain ⟨Q, hQ, _, hπ⟩ := T.exists_height_one_prime_uniformizer hN 0 hp
  refine ⟨p, Q, ?_, hQ, hπ⟩
  change (((T.initial (LaurentPolynomial.T 1 - 1) : T.stage 0) : A) : ℂ) = _
  rw [map_sub, map_one]
  change ((T.initial (LaurentPolynomial.T 1) : A) : ℂ) - 1 = _
  rw [hT]

/-- At the chosen height-one prime, the normalized additive valuation of `exp(1) - 1` is one. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_addVal_eq_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A) (hQ : Q.asIdeal.height = 1),
      (x : ℂ) = Complex.exp 1 - 1 ∧
      letI := h.isDVR_at_height_one Q.asIdeal hQ
      IsDiscreteValuationRing.addVal (Localization.AtPrime Q.asIdeal)
        (algebraMap A (Localization.AtPrime Q.asIdeal) x) = 1 := by
  obtain ⟨x, Q, hx, hQ, hp⟩ := h.exists_height_one_prime_exp_one_sub_one
  letI := h.isDVR_at_height_one Q.asIdeal hQ
  exact ⟨x, Q, hQ, hx, IsDiscreteValuationRing.addVal_uniformizer hp⟩

/-- A principal uniformizer for a height-one DVR cannot be a square in its fraction field. -/
private theorem not_isSquare_uniformizer {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {u : R} (hu : Irreducible u) : ¬ IsSquare (algebraMap R K u) := by
  rintro ⟨y, hy⟩
  have hyI : IsIntegral R y := IsIntegral.of_pow (by decide : 0 < (2 : ℕ)) (by
    rw [pow_two, ← hy]
    exact isIntegral_algebraMap)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hyI
  have huz : u = z * z := (IsFractionRing.injective R K) (by rw [map_mul, hz, hy])
  have hunit := (hu.isUnit_or_isUnit huz).elim id id
  exact hu.not_isUnit (huz.symm ▸ hunit.mul hunit)

/-- The scalar `exp(1) - 1` is a nonsquare in the actual fraction field. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_nonsquare
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ x : A, (x : ℂ) = Complex.exp 1 - 1 ∧ ¬ IsSquare (algebraMap A (FractionRing A) x) := by
  obtain ⟨x, Q, hx, hQ, hp⟩ := h.exists_height_one_prime_exp_one_sub_one
  let L := Localization.AtPrime Q.asIdeal
  letI : IsDiscreteValuationRing L := h.isDVR_at_height_one Q.asIdeal hQ
  refine ⟨x, hx, ?_⟩
  rw [IsScalarTower.algebraMap_apply A L (FractionRing A)]
  exact not_isSquare_uniformizer (R := L) (K := FractionRing A) hp

/-- The quadratic polynomial for the example is irreducible over the actual value field. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ x : A, (x : ℂ) = Complex.exp 1 - 1 ∧ Irreducible
      ((Polynomial.X : Polynomial (FractionRing A)) ^ 2 - Polynomial.C (algebraMap A (FractionRing A) x)) := by
  obtain ⟨x, hx, hn⟩ := h.exists_exp_one_sub_one_nonsquare
  refine ⟨x, hx, X_pow_sub_C_irreducible_of_prime Nat.prime_two fun y hy => ?_⟩
  exact hn ⟨y, hy.symm.trans (pow_two y)⟩

end

end EValuesFactorization
