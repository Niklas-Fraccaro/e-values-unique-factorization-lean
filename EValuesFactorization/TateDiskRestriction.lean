import EValuesFactorization.TateDiskDerivative

/-! Analytic restriction between concentric closed Tate disks. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {s r : ℝ≥0}
  [Fact (0 < s)] [Fact (0 < r)]

private def restrictPolynomial : GaussPolynomial K r →+* GaussPolynomial K s :=
  RingHom.id K[X]

private theorem restrictPolynomial_lipschitz (hsr : s ≤ r) :
    LipschitzWith 1 (restrictPolynomial (K := K) (s := s) (r := r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  change (gaussNNNorm s ((P : K[X]) - (Q : K[X])) : ℝ) ≤
    (gaussNNNorm r ((P : K[X]) - (Q : K[X])) : ℝ)
  exact_mod_cast (Finset.sup_le fun n _ =>
    (mul_le_mul_left' (pow_le_pow_left₀ (zero_le s) hsr n) _).trans
      (gaussNNNorm_coeff_le r ((P : K[X]) - (Q : K[X])) n) :
      gaussNNNorm s ((P : K[X]) - (Q : K[X])) ≤ gaussNNNorm r ((P : K[X]) - (Q : K[X])))

/-- Restriction to a smaller closed disk extends the identity on polynomials. -/
def restrict (hsr : s ≤ r) : TateDisk K r →+* TateDisk K s :=
  mapRingHom restrictPolynomial (restrictPolynomial_lipschitz hsr).continuous

theorem continuous_restrict (hsr : s ≤ r) : Continuous (restrict (K := K) hsr) :=
  UniformSpace.Completion.continuous_map

@[simp] theorem restrict_coe (hsr : s ≤ r) (P : GaussPolynomial K r) :
    restrict hsr (P : TateDisk K r) =
      (↑(show GaussPolynomial K s from (P : K[X])) : TateDisk K s) :=
  UniformSpace.Completion.map_coe (restrictPolynomial_lipschitz hsr).uniformContinuous P

/-- Restriction to the same disk is the identity. -/
theorem restrict_self_eq (r : ℝ≥0) [Fact (0 < r)] :
    restrict (K := K) (le_refl r) = RingHom.id (TateDisk K r) := by
  ext f
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_restrict (le_refl r)) continuous_id
  | ih P => exact restrict_coe (le_refl r) P

@[simp] theorem restrict_derivative (hsr : s ≤ r) (f : TateDisk K r) :
    restrict hsr (derivative f) = derivative (restrict hsr f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((continuous_restrict hsr).comp continuous_derivative)
        (continuous_derivative.comp (continuous_restrict hsr))
  | ih P => simp only [restrict_coe, derivative_coe]

@[simp] theorem taylor_restrict [CompleteSpace K] (hsr : s ≤ r) (f : TateDisk K r) :
    taylor s (restrict hsr f) = taylor r f := by
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((continuous_taylor s).comp (continuous_restrict hsr)) (continuous_taylor r)
  | ih P => simp only [restrict_coe, taylor_coe]

end EValuesFactorization.TateDisk
