import EValuesFactorization.ChristolScalarProjection
import EValuesFactorization.PowerSeriesGaugeRadius
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The normalized scalar regular-singular solution at a translated point. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NontriviallyNormedField K] [CharZero K] [Algebra ℤ_[p] K]

/-- The normalized formal solution `(1 + X/t)^a` with p-integral exponent. -/
def padicMonomialSolution (a : ℤ_[p]) (t : K) : K⟦X⟧ :=
  PowerSeries.rescale t⁻¹ (PowerSeries.binomialSeries K a)

theorem coeff_padicMonomialSolution (a : ℤ_[p]) (t : K) (n : ℕ) :
    PowerSeries.coeff K n (padicMonomialSolution a t) =
      t⁻¹ ^ n * algebraMap ℤ_[p] K (mahler n a) := by
  rw [padicMonomialSolution, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    mahler_apply, Algebra.smul_def, mul_one]

@[simp] theorem constantCoeff_padicMonomialSolution (a : ℤ_[p]) (t : K) :
    PowerSeries.constantCoeff K (padicMonomialSolution a t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_padicMonomialSolution, pow_zero,
    mahler_apply, Ring.choose_zero_right, map_one, mul_one]

/-- The monomial solution at a nonzero center has at least the radius
equal to the norm of that center. -/
theorem le_powerSeriesRadius_padicMonomialSolution [IsBoundedSMul ℤ_[p] K]
    (a : ℤ_[p]) {t : K} (ht : t ≠ 0) :
    (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (padicMonomialSolution a t) := by
  apply (FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n (padicMonomialSolution a t))).le_radius_of_bound 1
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm, coeff_padicMonomialSolution, norm_mul, norm_pow,
    norm_inv, mul_right_comm, ← mul_pow, coe_nnnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht),
    one_pow, one_mul]
  rw [← mul_one (algebraMap ℤ_[p] K (mahler n a)), ← Algebra.smul_def]
  exact (norm_smul_le _ _).trans (by
    simpa only [norm_one, mul_one] using (PadicInt.norm_le_one (mahler n a)))

private theorem padicMonomialSolution_recurrence (a : ℤ_[p]) {t : K} (ht : t ≠ 0) (n : ℕ) :
    t * (n + 1 : K) * PowerSeries.coeff K (n + 1) (padicMonomialSolution a t) =
      (algebraMap ℤ_[p] K a - (n : K)) *
        PowerSeries.coeff K n (padicMonomialSolution a t) := by
  have hCoeff :
      (n + 1 : K) * algebraMap ℤ_[p] K (mahler (n + 1) a) =
        (algebraMap ℤ_[p] K a - (n : K)) * algebraMap ℤ_[p] K (mahler n a) := by
    simp only [algebraMap_mahler_eq_descPochhammer_div, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      show (n : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n]
    <;> ring
  rw [coeff_padicMonomialSolution, coeff_padicMonomialSolution, pow_succ]
  calc
    _ = (t * t⁻¹) * t⁻¹ ^ n * ((n + 1 : K) * algebraMap ℤ_[p] K (mahler (n + 1) a)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul, hCoeff]; ring

/-- This same normalized series solves the translated regular-singular
equation `(t + X) y' = a y`. -/
theorem padicMonomialSolution_equation (a : ℤ_[p]) {t : K} (ht : t ≠ 0) :
    (PowerSeries.C K t + PowerSeries.X) * PowerSeries.derivative K (padicMonomialSolution a t) =
      PowerSeries.C K (algebraMap ℤ_[p] K a) * padicMonomialSolution a t := by
  ext n
  have hRec := padicMonomialSolution_recurrence a ht n
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simpa only [Nat.cast_zero, zero_add, sub_zero, add_zero, one_mul, mul_one, Nat.zero_add] using hRec
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast at hRec ⊢
    linear_combination hRec

end EValuesFactorization
