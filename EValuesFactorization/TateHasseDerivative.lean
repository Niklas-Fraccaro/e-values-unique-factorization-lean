import EValuesFactorization.TateDiskDerivative
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! Bounded Hasse differentiation on a fixed closed Tate disk. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s : ℝ≥0} [Fact (0 < s)]

private def polynomialHasseDerivative (n : ℕ) (P : GaussPolynomial K s) : GaussPolynomial K s :=
  Polynomial.hasseDeriv n (P : K[X])

private theorem polynomialHasseDerivative_lipschitz (n : ℕ) :
    LipschitzWith (s ^ n)⁻¹ (polynomialHasseDerivative (K := K) (s := s) n) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_pow]
  change (gaussNNNorm s (Polynomial.hasseDeriv n (P : K[X]) - Polynomial.hasseDeriv n (Q : K[X])) : ℝ) ≤
    ((s : ℝ) ^ n)⁻¹ * (gaussNNNorm s ((P : K[X]) - (Q : K[X])) : ℝ)
  rw [← map_sub, mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (NNReal.coe_pos.mpr (Fact.out : 0 < s)) n)).mpr
  exact_mod_cast gaussNNNorm_hasseDeriv_mul_pow_le s ((P : K[X]) - (Q : K[X])) n

/-- The continuous extension of the polynomial Hasse derivative of order `n`. -/
def hasseDerivative (n : ℕ) : TateDisk K s → TateDisk K s :=
  UniformSpace.Completion.map (polynomialHasseDerivative n)

theorem continuous_hasseDerivative (n : ℕ) :
    Continuous (hasseDerivative (K := K) (s := s) n) :=
  UniformSpace.Completion.continuous_map

@[simp] theorem hasseDerivative_coe (n : ℕ) (P : GaussPolynomial K s) :
    hasseDerivative n (P : TateDisk K s) =
      (↑(show GaussPolynomial K s from Polynomial.hasseDeriv n (P : K[X])) : TateDisk K s) :=
  UniformSpace.Completion.map_coe (polynomialHasseDerivative_lipschitz n).uniformContinuous P

theorem norm_hasseDerivative_mul_pow_le (n : ℕ) (f : TateDisk K s) :
    ‖hasseDerivative n f‖ * (s : ℝ) ^ n ≤ ‖f‖ := by
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le ((continuous_hasseDerivative n).norm.mul continuous_const) continuous_norm
  | ih P =>
      rw [hasseDerivative_coe, norm_coe, norm_coe]
      change (gaussNNNorm s (Polynomial.hasseDeriv n (P : K[X])) : ℝ) * (s : ℝ) ^ n ≤
        (gaussNNNorm s (P : K[X]) : ℝ)
      exact_mod_cast gaussNNNorm_hasseDeriv_mul_pow_le s (P : K[X]) n

private theorem iterate_derivative_coe (n : ℕ) (P : GaussPolynomial K s) :
    (derivative^[n]) (P : TateDisk K s) =
      (↑(show GaussPolynomial K s from (Polynomial.derivative^[n]) (P : K[X])) : TateDisk K s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, derivative_coe, Function.iterate_succ_apply']

/-- Ordinary derivative iterates differ from Hasse derivatives by a factorial. -/
theorem factorial_smul_hasseDerivative (n : ℕ) (f : TateDisk K s) :
    (n.factorial : K) • hasseDerivative n f = (derivative^[n]) f := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((continuous_hasseDerivative n).const_smul (n.factorial : K))
        ((continuous_derivative (K := K) (r := s)).iterate n)
  | ih P =>
      rw [hasseDerivative_coe, ← coe_smul, iterate_derivative_coe]
      apply congrArg ((↑) : GaussPolynomial K s → TateDisk K s)
      have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) n) (P : K[X])
      simpa only [LinearMap.smul_apply, Nat.cast_smul_eq_nsmul] using h

/-- Evaluating the Hasse derivative at the disk center gives the matching
Taylor coefficient. -/
theorem evalAtZero_hasseDerivative [CompleteSpace K] (n : ℕ) (f : TateDisk K s) :
    evalAtZero s (hasseDerivative n f) = PowerSeries.coeff K n (taylor s f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      have hEval : Continuous (evalAtZero (K := K) s) := continuous_extension
      exact isClosed_eq (hEval.comp (continuous_hasseDerivative n))
        ((PowerSeries.WithPiTopology.continuous_coeff K n).comp (continuous_taylor s))
  | ih P =>
      rw [hasseDerivative_coe, evalAtZero_coe, coeff_taylor_coe]
      change (Polynomial.hasseDeriv n (P : K[X])).coeff 0 = (P : K[X]).coeff n
      simp [Polynomial.hasseDeriv_coeff]

/-- Hasse differentiation as a bounded linear operator on the Tate disk. -/
def hasseDerivativeLinear (n : ℕ) : TateDisk K s →L[K] TateDisk K s where
  toFun := hasseDerivative n
  map_add' f g := by
    refine UniformSpace.Completion.induction_on₂ f g ?_ ?_
    · exact isClosed_eq ((continuous_hasseDerivative n).comp continuous_add)
        (((continuous_hasseDerivative n).comp continuous_fst).add
          ((continuous_hasseDerivative n).comp continuous_snd))
    · intro P Q
      rw [← UniformSpace.Completion.coe_add, hasseDerivative_coe, hasseDerivative_coe,
        hasseDerivative_coe, ← UniformSpace.Completion.coe_add]
      exact congrArg ((↑) : GaussPolynomial K s → TateDisk K s)
        ((Polynomial.hasseDeriv n).map_add (P : K[X]) (Q : K[X]))
  map_smul' c f := by
    refine UniformSpace.Completion.induction_on f ?_ ?_
    · exact isClosed_eq ((continuous_hasseDerivative n).comp (continuous_const_smul c))
        ((continuous_hasseDerivative n).const_smul c)
    · intro P
      rw [← coe_smul, hasseDerivative_coe, hasseDerivative_coe, ← coe_smul]
      exact congrArg ((↑) : GaussPolynomial K s → TateDisk K s)
        ((Polynomial.hasseDeriv n).map_smul c (P : K[X]))
  cont := continuous_hasseDerivative n

end EValuesFactorization.TateDisk
