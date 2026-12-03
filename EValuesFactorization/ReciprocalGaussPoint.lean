import EValuesFactorization.GenericRationalTaylor
import Mathlib.Algebra.Polynomial.Reverse

/-! Reciprocal power substitutions preserve the Gauss point of the unit disk. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

variable {K E : Type*} [NormedField K] [NontriviallyNormedField E] [Algebra K E]

private theorem gaussNNNorm_one_reverse (P : K[X]) :
    gaussNNNorm 1 P.reverse = gaussNNNorm 1 P := by
  have hCoeff (p : K[X]) (k : ℕ) : ‖p.coeff k‖₊ ≤ gaussNNNorm 1 p := by
    simpa only [one_pow, mul_one] using gaussNNNorm_coeff_le 1 p k
  apply le_antisymm
  · show Finset.sup P.reverse.support (fun i => ‖P.reverse.coeff i‖₊ * (1 : ℝ≥0) ^ i) ≤ _
    apply Finset.sup_le
    intro k _
    rw [one_pow, mul_one, coeff_reverse]
    exact hCoeff P _
  · show Finset.sup P.support (fun i => ‖P.coeff i‖₊ * (1 : ℝ≥0) ^ i) ≤ _
    apply Finset.sup_le
    intro k _
    rw [one_pow, mul_one, ← revAt_invol (N := P.natDegree) (i := k), ← coeff_reverse]
    exact hCoeff P.reverse _

/-- Every positive integral power of a unit-radius Gauss point is a
unit-radius Gauss point over the same base field. -/
theorem IsGaussPoint.pow_unit {t : E} (ht : IsGaussPoint (K := K) 1 t)
    {m : ℕ} (hm : 0 < m) : IsGaussPoint (K := K) 1 (t ^ m) := by
  intro P
  have h := ht (Polynomial.expand K m P)
  change ‖Polynomial.aeval t (Polynomial.expand K m P)‖₊ = _ at h
  rw [Polynomial.expand_aeval, gaussNNNorm_expand 1 hm, one_pow] at h
  exact h

/-- The reciprocal of a unit-radius Gauss point is a unit-radius Gauss
point over the same base field. -/
theorem IsGaussPoint.inv_unit {t : E} (ht : IsGaussPoint (K := K) 1 t) :
    IsGaussPoint (K := K) 1 t⁻¹ := by
  have hNorm : ‖t‖₊ = 1 := by
    have h := ht (X : K[X])
    rw [Polynomial.eval₂_X] at h
    rw [h, gaussNNNorm, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, nnnorm_one,
      one_pow, mul_one]
    exact one_ne_zero
  have ht₀ : t ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at hNorm
    exact zero_ne_one hNorm
  letI : Invertible t := invertibleOfNonzero ht₀
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht₀)
  intro P
  have h := eval₂_reverse_mul_pow (algebraMap K E) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at h
  rw [← h, nnnorm_mul, nnnorm_pow, nnnorm_inv, hNorm, inv_one, one_pow, mul_one,
    ht, gaussNNNorm_one_reverse]

end EValuesFactorization
