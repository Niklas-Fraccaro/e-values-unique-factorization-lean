import EValuesFactorization.GaussDiskTranslation
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Differentiation on closed Tate disks and its compatibility with generic translation. -/

noncomputable section

open Polynomial
open scoped NNReal PowerSeries PowerSeries.WithPiTopology Topology

namespace EValuesFactorization.TateDisk

open UniformSpace.Completion

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ≥0} [Fact (0 < r)]

private theorem gaussNNNorm_derivative_mul_le (r : ℝ≥0) (P : K[X]) :
    gaussNNNorm r P.derivative * r ≤ gaussNNNorm r P := by
  have h := gaussNNNorm_hasseDeriv_mul_pow_le r P 1
  simpa only [hasseDeriv_one, pow_one] using h

private def polynomialDerivative (P : GaussPolynomial K r) : GaussPolynomial K r :=
  Polynomial.derivative (P : K[X])

private theorem polynomialDerivative_lipschitz :
    LipschitzWith r⁻¹ (polynomialDerivative (K := K) (r := r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv]
  change (gaussNNNorm r ((P : K[X]).derivative - (Q : K[X]).derivative) : ℝ) ≤
    (r : ℝ)⁻¹ * (gaussNNNorm r ((P : K[X]) - (Q : K[X])) : ℝ)
  rw [← map_sub, mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ (NNReal.coe_pos.mpr (Fact.out : 0 < r))).mpr
  exact_mod_cast gaussNNNorm_derivative_mul_le r ((P : K[X]) - (Q : K[X]))

/-- Differentiation on the fixed closed Tate disk is the continuous extension of polynomial
differentiation. -/
def derivative (f : TateDisk K r) : TateDisk K r :=
  UniformSpace.Completion.map polynomialDerivative f

theorem continuous_derivative : Continuous (derivative (K := K) (r := r)) :=
  UniformSpace.Completion.continuous_map

@[simp] theorem derivative_coe (P : GaussPolynomial K r) :
    derivative (P : TateDisk K r) =
      (↑(show GaussPolynomial K r from (P : K[X]).derivative) : TateDisk K r) :=
  UniformSpace.Completion.map_coe polynomialDerivative_lipschitz.uniformContinuous P

/-- The derivative of the Tate disk has operator norm bounded by the reciprocal radius. -/
theorem norm_derivative_mul_le (f : TateDisk K r) :
    ‖derivative f‖ * (r : ℝ) ≤ ‖f‖ := by
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (continuous_derivative.norm.mul continuous_const) continuous_norm
  | ih P =>
      rw [derivative_coe, norm_coe, norm_coe]
      change (gaussNNNorm r ((P : K[X]).derivative) : ℝ) * (r : ℝ) ≤
        (gaussNNNorm r (P : K[X]) : ℝ)
      exact_mod_cast gaussNNNorm_derivative_mul_le r (P : K[X])

/-- Formal Taylor expansion intertwines analytic differentiation and the formal derivative. -/
theorem taylor_derivative [CompleteSpace K] (f : TateDisk K r) :
    taylor r (derivative f) = PowerSeries.derivative K (taylor r f) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      have h (m : ℕ) : Continuous fun f : TateDisk K r => PowerSeries.coeff K m (taylor r f) :=
        (PowerSeries.WithPiTopology.continuous_coeff K m).comp (continuous_taylor r)
      exact isClosed_eq ((h n).comp continuous_derivative)
        ((h (n + 1)).mul continuous_const)
  | ih P =>
      rw [derivative_coe, coeff_taylor_coe, coeff_taylor_coe]
      change ((P : K[X]).derivative).coeff n = (P : K[X]).coeff (n + 1) * (n + 1 : K)
      exact Polynomial.coeff_derivative _ _

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] {t : E}

omit [IsUltrametricDist K] [IsUltrametricDist E] [CompleteSpace E] in
private theorem polynomialTaylorAt_derivative (P : K[X]) :
    PowerSeries.derivative E (polynomialTaylorAt t P) = polynomialTaylorAt t P.derivative := by
  change PowerSeries.derivative E
    (Polynomial.toPowerSeries (Polynomial.taylor t (P.map (algebraMap K E)))) =
    Polynomial.toPowerSeries (Polynomial.taylor t (P.derivative.map (algebraMap K E)))
  rw [PowerSeries.derivative_coe]
  apply congrArg Polynomial.toPowerSeries
  rw [← Polynomial.derivative_map]
  simp only [Polynomial.taylor_apply, Polynomial.derivative_comp, map_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul]

/-- Translation to the generic point commutes with the Tate-disk derivative. -/
theorem translateToGaussPoint_derivative (ht : IsGaussPoint (K := K) r t) (f : TateDisk K r) :
    translateToGaussPoint ht (derivative f) = derivative (translateToGaussPoint ht f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((isometry_translateToGaussPoint ht).continuous.comp continuous_derivative)
        (continuous_derivative.comp (isometry_translateToGaussPoint ht).continuous)
  | ih P =>
      apply taylor_injective r
      rw [taylor_derivative, taylor_translateToGaussPoint_coe, derivative_coe,
        taylor_translateToGaussPoint_coe]
      exact (polynomialTaylorAt_derivative (t := t) (P : K[X])).symm

end EValuesFactorization.TateDisk
