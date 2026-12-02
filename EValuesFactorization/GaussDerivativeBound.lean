import EValuesFactorization.GaussRationalField
import EValuesFactorization.GenericRationalTaylor
import Stage14RationalOrdinaryDerivation

/-! The ordinary scalar derivative has operator norm at most the inverse
Gauss radius on rational functions. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ≥0}

/-- Boundedness of the rational scalar derivative with the exact Gauss
radius in the denominator. -/
theorem gaussRationalNNNorm_derivative_mul_le (hr : 0 < r) (f : RatFunc K) :
    gaussRationalNNNorm hr (stage14_rationalOrdinaryDerivation f) * r ≤
      gaussRationalNNNorm hr f := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) f
  let M := algebraMap K[X] (RatFunc K)
  let g : RatFunc K →*₀ ℝ≥0 := gaussRationalNNNorm hr
  have hgQ : 0 < g (M Q) := pos_iff_ne_zero.mpr
    ((map_ne_zero g).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ))
  have hP : gaussNNNorm r P.derivative * r ≤ gaussNNNorm r P := by
    simpa only [hasseDeriv_one, pow_one] using gaussNNNorm_hasseDeriv_mul_pow_le r P 1
  have hQ' : gaussNNNorm r Q.derivative * r ≤ gaussNNNorm r Q := by
    simpa only [hasseDeriv_one, pow_one] using gaussNNNorm_hasseDeriv_mul_pow_le r Q 1
  change g (stage14_rationalOrdinaryDerivation (M P / M Q)) * r ≤ g (M P / M Q)
  rw [Derivation.leibniz_div, stage14_rationalOrdinaryDerivation_polynomial,
    stage14_rationalOrdinaryDerivation_polynomial, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← M.map_mul, ← M.map_mul, ← M.map_sub, map_mul, map_pow, map_inv₀, map_div₀,
    inv_pow, mul_assoc, mul_comm ((g (M Q) ^ (2 : ℕ))⁻¹), ← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos hgQ 2)).mpr
  rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hgQ.ne']
  change gaussRationalNNNorm hr (M (Q * P.derivative - P * Q.derivative)) * r ≤
    gaussRationalNNNorm hr (M P) * gaussRationalNNNorm hr (M Q)
  simp only [M, gaussRationalNNNorm_algebraMap, sub_eq_add_neg]
  apply (mul_le_mul_right' (gaussNNNorm_add_le_max r _ _) r).trans
  rw [max_mul_of_nonneg _ _ (zero_le r), gaussNNNorm_mul hr, gaussNNNorm_neg,
    gaussNNNorm_mul hr, mul_assoc, mul_assoc]
  exact max_le ((mul_le_mul_left' hP _).trans_eq (mul_comm _ _)) (mul_le_mul_left' hQ' _)

/-- The derivative acts on the rational field endowed with the Gauss norm. -/
def gaussRationalDerivative (hr : 0 < r) (f : GaussRationalField K hr) :
    GaussRationalField K hr := stage14_rationalOrdinaryDerivation (f : RatFunc K)

theorem nnnorm_gaussRationalDerivative_le (hr : 0 < r) (f : GaussRationalField K hr) :
    ‖gaussRationalDerivative hr f‖₊ ≤ r⁻¹ * ‖f‖₊ := by
  change gaussRationalNNNorm hr (stage14_rationalOrdinaryDerivation (f : RatFunc K)) ≤
    r⁻¹ * gaussRationalNNNorm hr (f : RatFunc K)
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hr).mpr (gaussRationalNNNorm_derivative_mul_le hr f)

end EValuesFactorization
