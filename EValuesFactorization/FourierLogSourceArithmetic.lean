import EValuesFactorization.FourierLogBlockEquiv
import EValuesFactorization.LaplaceCoefficientArithmetic

/-! Arithmetic recovery for the original source coefficients of an actual Fourier log block. -/

noncomputable section

open NumberField StrictEUnit WideEIntegralClosed
open scoped LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

local notation "L" => LaurentSeries (Polynomial K)

theorem fourierLogBlock_laplaceCoefficient
    (a : ℚ) (hShift : ∀ n : ℕ, a + (n + 1 : ℕ) ≠ 0)
    (ha : ∀ k : ℤ, (a : K) ≠ (k : K)) (s : L) (t n : ℕ) :
    factorialLogLaplaceCoefficients a hShift (fourierLogBlockEquiv (a : K) ha s) t n =
      (n.factorial : K) * (s.coeff (n : ℤ)).coeff t := by
  unfold factorialLogLaplaceCoefficients
  rw [fourierLogBlockEquiv_laplace]

private theorem rationalFourierShift_ne_zero (a : ℚ) (ha : ∀ k : ℤ, (a : K) ≠ (k : K)) :
    ∀ n : ℕ, a + (n + 1 : ℕ) ≠ 0 := by
  intro n h
  apply ha (-(n + 1 : ℤ))
  have hK : (a : K) + (n + 1 : ℕ) = 0 := by exact_mod_cast h
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  exact eq_neg_iff_add_eq_zero.mpr (by simpa only [Nat.cast_add, Nat.cast_one] using hK)

/-- Strict arithmetic of the Fourier block gives strict arithmetic of the
factorially normalized coefficients in the original logarithmic source. -/
theorem fourierLogBlock_hasStrictSourceArithmetic
    (a : ℚ) (ha : ∀ k : ℤ, (a : K) ≠ (k : K)) (s : L)
    (d : ℕ) (hDegree : ∀ n, (s.coeff n).natDegree ≤ d)
    (hu : LogSeriesPrefixArithmetic (fourierLogBlockEquiv (a : K) ha s))
    (hconj : ∃ G : ℝ, 1 ≤ G ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (m j : ℕ),
      ‖σ (((fourierLogBlockEquiv (a : K) ha s).coeff (m : ℤ)).coeff j)‖ ≤ G ^ (m + 1))
    (ι : K →ₐ[ℚ] AlgebraicComplex) (t : ℕ) :
    HasStrictEArithmetic (fun n => ι ((n.factorial : K) * (s.coeff (n : ℤ)).coeff t)) := by
  let u := fourierLogBlockEquiv (a : K) ha s
  have h := rationalLogLaplace_hasStrictEArithmetic a (rationalFourierShift_ne_zero a ha) u d
    (fun n => fourierLogBlockEquiv_degree_bound (a : K) ha s d hDegree ((n : ℤ) + 1)) hu hconj ι t
  simpa only [u, fourierLogBlock_laplaceCoefficient] using h

/-- Broad arithmetic of the Fourier block gives broad arithmetic of the
factorially normalized coefficients in the original logarithmic source. -/
theorem fourierLogBlock_hasWideSourceArithmetic
    (a : ℚ) (ha : ∀ k : ℤ, (a : K) ≠ (k : K)) (s : L)
    (d : ℕ) (hDegree : ∀ n, (s.coeff n).natDegree ≤ d)
    (hu : HasSubfactorialPrefixDenominators fun N D =>
      ∀ m ≤ N, ∀ t, IsIntegral ℤ ((D : K) * ((fourierLogBlockEquiv (a : K) ha s).coeff (m : ℤ)).coeff t))
    (hconj : ∀ ε : ℝ, 0 < ε → ∃ G : ℝ, 1 ≤ G ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (m j : ℕ),
      ‖σ (((fourierLogBlockEquiv (a : K) ha s).coeff (m : ℤ)).coeff j)‖ ≤ G * (m.factorial : ℝ) ^ ε)
    (ι : K →ₐ[ℚ] AlgebraicComplex) (t : ℕ) :
    WideE.HasWideEArithmetic (fun n => ι ((n.factorial : K) * (s.coeff (n : ℤ)).coeff t)) := by
  let u := fourierLogBlockEquiv (a : K) ha s
  have h := rationalLogLaplace_hasWideEArithmetic a (rationalFourierShift_ne_zero a ha) u d
    (fun n => fourierLogBlockEquiv_degree_bound (a : K) ha s d hDegree ((n : ℤ) + 1)) hu hconj ι t
  simpa only [u, fourierLogBlock_laplaceCoefficient] using h

end EValuesFactorization
