import EValuesFactorization.LaurentFourierGauge
import Stage14RationalOrdinaryDerivation

/-! Expansion of the Fourier parameter field at its point at infinity. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "S" => K⸨X⸩

private def fourierParameterPolynomialMap : K[X] →ₐ[K] S :=
  laurentPolynomialToSeriesAtInfinity.comp Polynomial.toLaurentAlg

private theorem fourierParameterPolynomialMap_injective :
    Function.Injective (fourierParameterPolynomialMap (K := K)) := by
  intro p q hpq
  change laurentPolynomialToSeries (LaurentPolynomial.invert (Polynomial.toLaurent p)) =
    laurentPolynomialToSeries (LaurentPolynomial.invert (Polynomial.toLaurent q)) at hpq
  have h := laurentPolynomialToSeries_injective (k := K) hpq
  exact Polynomial.toLaurent_injective ((LaurentPolynomial.invert (R := K)).injective h)

private theorem fourierParameterPolynomialMap_X :
    fourierParameterPolynomialMap (Polynomial.X : K[X]) = single (-1 : ℤ) (1 : K) := by
  change laurentPolynomialToSeries (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : K[X]))) = _
  rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  exact laurentPolynomialToSeries_single (-1) 1

private def rationalFourierExpansionRing : RatFunc K →+* S :=
  RatFunc.liftRingHom fourierParameterPolynomialMap.toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ fourierParameterPolynomialMap_injective)

private theorem rationalFourierExpansionRing_polynomial (p : K[X]) :
    rationalFourierExpansionRing (algebraMap K[X] (RatFunc K) p) = fourierParameterPolynomialMap p := by
  simpa only [rationalFourierExpansionRing, map_one, div_one] using
    (RatFunc.liftRingHom_apply_div (fourierParameterPolynomialMap (K := K)).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ fourierParameterPolynomialMap_injective) p 1)

/-- Embed rational functions of the transformed coordinate in Laurent series
in its reciprocal. In particular every nonzero rational coefficient acts invertibly. -/
def rationalFourierExpansion : RatFunc K →ₐ[K] S where
  __ := rationalFourierExpansionRing
  commutes' c := by
    change rationalFourierExpansionRing (algebraMap K (RatFunc K) c) = _
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K) c, rationalFourierExpansionRing_polynomial]
    exact fourierParameterPolynomialMap.commutes c

theorem rationalFourierExpansion_X :
    rationalFourierExpansion (RatFunc.X : RatFunc K) = single (-1 : ℤ) (1 : K) := by
  rw [← RatFunc.algebraMap_X]
  exact (rationalFourierExpansionRing_polynomial Polynomial.X).trans fourierParameterPolynomialMap_X

private theorem laurentInfinityDerivation_reciprocal :
    laurentInfinityDerivation (single (-1 : ℤ) (1 : K)) = 1 := by
  rw [← fourierParameterPolynomialMap_X]
  change laurentInfinityDerivation (laurentPolynomialToSeriesAtInfinity
    (Polynomial.toLaurent (Polynomial.X : K[X]))) = 1
  rw [Polynomial.toLaurent_X, ← laurentPolynomialToSeriesAtInfinity_finiteLaurentDerivation,
    finiteLaurentDerivation_coordinate, map_one]

private theorem fourierParameterPolynomialMap_derivative (p : K[X]) :
    laurentInfinityDerivation (fourierParameterPolynomialMap p) = fourierParameterPolynomialMap p.derivative := by
  have hEval : fourierParameterPolynomialMap = Polynomial.aeval (single (-1 : ℤ) (1 : K)) := by
    apply Polynomial.algHom_ext
    rw [fourierParameterPolynomialMap_X, Polynomial.aeval_X]
  rw [hEval, Derivation.map_aeval, laurentInfinityDerivation_reciprocal, smul_eq_mul, mul_one]

/-- Expanding the Fourier parameter at infinity intertwines its rational
derivative with ordinary differentiation in the original reciprocal coordinate. -/
theorem rationalFourierExpansion_derivative (q : RatFunc K) :
    laurentInfinityDerivation (rationalFourierExpansion q) =
      rationalFourierExpansion (stage14_rationalOrdinaryDerivation q) := by
  change laurentInfinityDerivation (rationalFourierExpansionRing q) =
    rationalFourierExpansionRing (stage14_rationalOrdinaryDerivation q)
  induction q using RatFunc.induction_on
  rename_i p q hq
  rw [map_div₀, Derivation.leibniz_div, Derivation.leibniz_div,
    stage14_rationalOrdinaryDerivation_polynomial, stage14_rationalOrdinaryDerivation_polynomial]
  simp only [rationalFourierExpansionRing_polynomial, fourierParameterPolynomialMap_derivative,
    smul_eq_mul, map_sub, map_mul, map_pow, map_div₀, map_inv₀]

end EValuesFactorization
