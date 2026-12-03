import EValuesFactorization.FiniteLogFourierRange
import EValuesFactorization.RamifiedFourierBlocks
import EValuesFactorization.RationalFourierHorizontal

/-! Realize the finite-log Fourier functionals in a common ramified differential field. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "P" => (K⸨X⸩)[X]
local notation "E" => RatFunc (LaurentSeries K)
local notation "LogSeries" => LaurentSeries (Polynomial K)

attribute [local instance] rationalFourierLogAlgebra

/-- Expand rational Fourier scalars in the reciprocal variable and then pull
them back to the fixed ramified coordinate. -/
def ramifiedFourierScalar (n : ℕ) (hn : n ≠ 0) : F →+* E :=
  (stage38_logAmbient (L := K)).toRingHom.comp
    ((stage38_logRamification n hn).toRingHom.comp
      ((Polynomial.C : LaurentSeries K →+* P).comp rationalFourierExpansion.toRingHom))

/-- The scalar algebra on the common Fourier solution field at this ramification. -/
def ramifiedFourierAlgebra (n : ℕ) (hn : n ≠ 0) : Algebra F E :=
  (ramifiedFourierScalar n hn).toAlgebra

theorem ramifiedFourierScalar_constant (n : ℕ) (hn : n ≠ 0) (c : K) :
    ramifiedFourierScalar n hn (algebraMap K F c) = algebraMap K E c := by
  let R := stage38_logRamification (K := K) n hn
  let i := stage38_logAmbient (L := K)
  change i (R (Polynomial.C (rationalFourierExpansion (algebraMap K F c)))) = _
  have hC : Polynomial.C (algebraMap K (LaurentSeries K) c) = algebraMap K P c := by
    rw [Polynomial.algebraMap_apply]
  rw [rationalFourierExpansion.commutes, hC, R.commutes, i.commutes]

theorem ramifiedFourierAlgebra_isScalarTower (n : ℕ) (hn : n ≠ 0) :
    @IsScalarTower K F E (@Algebra.toSMul K F _ _ inferInstance)
      (@Algebra.toSMul F E _ _ (ramifiedFourierAlgebra (K := K) n hn))
      (@Algebra.toSMul K E _ _ inferInstance) := by
  letI : Algebra F E := ramifiedFourierAlgebra n hn
  have h (c : K) : algebraMap K E c = algebraMap F E (algebraMap K F c) :=
    (ramifiedFourierScalar_constant n hn c).symm
  exact IsScalarTower.of_algebraMap_eq h

private theorem logPolynomialToCoefficientSeries_reciprocal (a : K) (p : P) :
    logPolynomialToCoefficientSeries (-(stage38_sourceCoordinate 1 * twistedLogPolynomialEuler a p)) =
      reciprocalLogSeriesDerivative a (logPolynomialToCoefficientSeries p) := by
  rw [map_neg, map_mul, stage38_sourceCoordinate, logPolynomialToCoefficientSeries_C,
    logLaurentCoefficientMap_single, map_one, logPolynomialToCoefficientSeries_twistedEuler,
    reciprocalLogSeriesDerivative, twistedLogCoefficientEuler_formula]
  rfl

/-- A horizontal finite-log solution with exponent m/n has a horizontal
realization in the common ramified fraction field. This realizes the rational
scalar multiplication and the derivation on the same formal branch. -/
theorem exists_ramifiedFourierSolution
    (A : Matrix ι ι (LaurentPolynomial K)) (n : ℕ) (hn : n ≠ 0) (m : ℤ) (a : K)
    (ha : (m : K) / (n : K) = a) (q : RationalFourierSpace A →ₗ[F] LogSeries)
    (hRange : ∀ z, ∃ p : P, logPolynomialToCoefficientSeries p = q z)
    (hD : ∀ z, q (rationalFourierDifferentiation A z) = reciprocalLogSeriesDerivative a (q z)) :
    letI : Algebra F E := ramifiedFourierAlgebra n hn
    ∃ Q : RationalFourierSpace A →ₗ[F] E,
      (∀ z p, logPolynomialToCoefficientSeries p = q z → Q z = ramifiedFourierLogBlock n hn m p) ∧
      (∀ z, ramifiedFourierDerivation n hn (Q z) = Q (rationalFourierDifferentiation A z)) := by
  letI : Algebra F E := ramifiedFourierAlgebra n hn
  let p := fun z => Classical.choose (hRange z)
  have hp (z : RationalFourierSpace A) : logPolynomialToCoefficientSeries (p z) = q z :=
    Classical.choose_spec (hRange z)
  have hAdd (u v : RationalFourierSpace A) : p (u + v) = p u + p v := by
    apply logPolynomialToCoefficientSeries_injective
    rw [hp, q.map_add, logPolynomialToCoefficientSeries.map_add, hp, hp]
  have hSmul (c : F) (z : RationalFourierSpace A) :
      p (c • z) = Polynomial.C (rationalFourierExpansion c) * p z := by
    apply logPolynomialToCoefficientSeries_injective
    rw [hp, map_mul, logPolynomialToCoefficientSeries_C, hp, map_smul]
    rfl
  let Q : RationalFourierSpace A →ₗ[F] E :=
    { toFun := fun z => ramifiedFourierLogBlock n hn m (p z)
      map_add' u v := by
        simp only [hAdd, ramifiedFourierLogBlock, map_add, mul_add]
      map_smul' c z := by
        change ramifiedFourierLogBlock n hn m (p (c • z)) =
          ramifiedFourierScalar n hn c * ramifiedFourierLogBlock n hn m (p z)
        rw [hSmul]
        simp only [ramifiedFourierLogBlock, ramifiedFourierScalar, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, map_mul]
        exact mul_left_comm _ _ _ }
  refine ⟨Q, ?_, ?_⟩
  · intro z f hf
    have h := logPolynomialToCoefficientSeries_injective ((hp z).trans hf.symm)
    change ramifiedFourierLogBlock n hn m (p z) = ramifiedFourierLogBlock n hn m f
    rw [h]
  · intro z
    have h : p (rationalFourierDifferentiation A z) =
        -(stage38_sourceCoordinate 1 * twistedLogPolynomialEuler a (p z)) := by
      apply logPolynomialToCoefficientSeries_injective
      rw [hp, hD, logPolynomialToCoefficientSeries_reciprocal, hp]
    change ramifiedFourierDerivation n hn (ramifiedFourierLogBlock n hn m (p z)) =
      ramifiedFourierLogBlock n hn m (p (rationalFourierDifferentiation A z))
    rw [h, ramifiedFourierDerivation_logBlock n hn m a ha]

end EValuesFactorization
