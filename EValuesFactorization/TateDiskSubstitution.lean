import EValuesFactorization.TateFractionCyclicVector
import EValuesFactorization.TateDiskUnits

/-! Bounded analytic substitution and its chain rule on a closed Tate disk. -/

noncomputable section

open Polynomial UniformSpace.Completion IsUltrametricDist
open scoped NNReal PowerSeries Topology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

private def polynomialSubstitution (a : TateDisk K r) : GaussPolynomial K r →+* TateDisk K r :=
  (Polynomial.aeval a).toRingHom

omit [CompleteSpace K] in
private theorem norm_polynomialSubstitution_le {a : TateDisk K r} (ha : ‖a‖ ≤ (r : ℝ))
    (p : GaussPolynomial K r) : ‖polynomialSubstitution a p‖ ≤ ‖p‖ := by
  change ‖(p : K[X]).eval₂ (algebraMap K (TateDisk K r)) a‖ ≤ _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg p)
  intro n _
  rw [TateDisk.norm_mul, norm_algebraMap']
  have hPow (n : ℕ) : ‖a ^ n‖ = ‖a‖ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, TateDisk.norm_mul, ih, pow_succ]
  rw [hPow]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha n)
    (norm_nonneg ((p : K[X]).coeff n))
  exact h.trans (by exact_mod_cast gaussNNNorm_coeff_le r (p : K[X]) n)

omit [CompleteSpace K] in
private theorem lipschitz_polynomialSubstitution {a : TateDisk K r} (ha : ‖a‖ ≤ (r : ℝ)) :
    LipschitzWith 1 (polynomialSubstitution a) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, ← map_sub (polynomialSubstitution a), dist_eq_norm, NNReal.coe_one, one_mul]
  exact norm_polynomialSubstitution_le ha (p - q)

/-- Substituting an analytic element of norm at most the closed disk radius
defines a continuous ring endomorphism of its Tate algebra. -/
def substitute (a : TateDisk K r) (ha : ‖a‖ ≤ (r : ℝ)) : TateDisk K r →+* TateDisk K r :=
  extensionHom (polynomialSubstitution a) (lipschitz_polynomialSubstitution ha).continuous

omit [CompleteSpace K] in
theorem continuous_substitute (a : TateDisk K r) (ha : ‖a‖ ≤ (r : ℝ)) :
    Continuous (substitute a ha) := UniformSpace.Completion.continuous_extension

omit [CompleteSpace K] in
@[simp] theorem substitute_coe (a : TateDisk K r) (ha : ‖a‖ ≤ (r : ℝ))
    (p : GaussPolynomial K r) :
    substitute a ha (p : TateDisk K r) = Polynomial.aeval a (p : K[X]) :=
  extensionHom_coe _ _ p

/-- Analytic substitution obeys the ordinary chain rule. -/
theorem derivative_substitute (a : TateDisk K r) (ha : ‖a‖ ≤ (r : ℝ)) (f : TateDisk K r) :
    derivative (substitute a ha f) = substitute a ha (derivative f) * derivative a := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq (continuous_derivative.comp (continuous_substitute a ha))
        (((continuous_substitute a ha).comp continuous_derivative).mul continuous_const)
  | ih P =>
      rw [derivative_coe, substitute_coe, substitute_coe]
      exact (ordinaryDerivation (K := K) (r := r)).map_aeval (P : K[X]) a

/-- Substitution by an element vanishing at the center preserves the
constant coefficient. -/
theorem evalAtZero_substitute (a : TateDisk K r) (ha : ‖a‖ ≤ (r : ℝ))
    (ha₀ : evalAtZero r a = 0) (f : TateDisk K r) :
    evalAtZero r (substitute a ha f) = evalAtZero r f := by
  have hc : Continuous (evalAtZero (K := K) r) := UniformSpace.Completion.continuous_extension
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq (hc.comp (continuous_substitute a ha)) hc
  | ih P =>
      rw [substitute_coe, evalAtZero_coe]
      change evalAtZero r ((P : K[X]).eval₂ (algebraMap K (TateDisk K r)) a) = _
      rw [Polynomial.hom_eval₂, ha₀, Polynomial.eval₂_at_zero]
      change evalAtZero r (algebraMap K (TateDisk K r) ((P : K[X]).coeff 0)) = _
      rw [← constantCoeff_taylor, taylor_algebraMap, PowerSeries.constantCoeff_C]

end EValuesFactorization.TateDisk
