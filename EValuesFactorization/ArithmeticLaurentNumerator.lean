import EValuesFactorization.ArithmeticLaurentRecognition
import EValuesFactorization.StrictValueEvaluation

/-! Arithmetic of the shifted Laurent coefficients of actual punctured E-functions. -/

noncomputable section

open HahnSeries StrictEUnit WideE LaurentPolynomial
open scoped LaurentSeries

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex

variable {K : Type*} [Field K]

private theorem shiftedLaurentFactorialCoefficients_eq_of_numerator
    (e : K →+* κ) (y : K⸨X⸩) (u : WidePunctured)
    (hReal : wideLaurentTaylor u = laurentSeriesMap e y)
    {f : ℂ → ℂ} (hf : IsWideEFunction f)
    (m : ℕ) (hNumerator : ∀ z : ℂˣ, u.val z = f z / (z : ℂ) ^ m)
    {a : ℕ → κ} (ha : HasFactorialExpansion f a) :
    shiftedLaurentFactorialCoefficients e m y = a := by
  let x := puncturedLaurentEmbedding (T 1)
  have hX (z : ℂˣ) : x.val z = (z : ℂ) := by
    change (puncturedLaurentEmbedding (T 1)).val z = _
    rw [puncturedLaurentEmbedding_coordinate]
    rfl
  have hMul : u * x ^ m = restrictWide hf := by
    apply Subtype.ext
    funext z
    change u.val z * (x.val z) ^ m = f z
    rw [hX]
    exact (eq_div_iff (pow_ne_zero _ z.ne_zero)).mp (hNumerator z)
  have h := congrArg wideLaurentTaylor hMul
  rw [map_mul, map_pow, hReal, show wideLaurentTaylor x = single (1 : ℤ) (1 : κ)
    from wideLaurentTaylor_coordinate, single_pow, one_pow, nsmul_eq_mul, mul_one,
    wideLaurentTaylor_restrictWide_factorial hf ha] at h
  funext n
  have hCoeff := congrArg (fun z : κ⸨X⸩ => z.coeff (n : ℤ)) h
  change (laurentSeriesMap e y * single (m : ℤ) (1 : κ)).coeff (n : ℤ) =
    (ofPowerSeries ℤ κ (PowerSeries.mk fun i => a i / (i.factorial : κ))).coeff (n : ℤ) at hCoeff
  rw [mul_comm (laurentSeriesMap e y), show (n : ℤ) = ((n : ℤ) - m) + m by omega,
    coeff_single_mul_add, one_mul, laurentSeriesMap_coeff,
    sub_add_cancel, ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] at hCoeff
  rw [shiftedLaurentFactorialCoefficients, map_mul, map_natCast, hCoeff, ← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- An actual strict Laurent E-function supplies strict arithmetic for its
formal numerator after clearing the same pole at the origin. -/
theorem exists_shiftedLaurentFactorialArithmetic_of_strictNumerator
    (e : K →+* κ) (y : K⸨X⸩) (u : WidePunctured)
    (hu : HasStrictNumerator u.val)
    (hReal : wideLaurentTaylor u = laurentSeriesMap e y) :
    ∃ m, HasStrictEArithmetic (shiftedLaurentFactorialCoefficients e m y) := by
  obtain ⟨f, hf, m, hNumerator⟩ := hu
  obtain ⟨a, hDiff, ha, hODE, hArithmetic⟩ := hf
  have hWide : IsWideEFunction f := isWideEFunction_of_strict ⟨a, hDiff, ha, hODE, hArithmetic⟩
  exact ⟨m, (shiftedLaurentFactorialCoefficients_eq_of_numerator
    e y u hReal hWide m hNumerator ha).symm ▸ hArithmetic⟩

/-- The same Taylor coefficient extraction for an actual broad Laurent E-function. -/
theorem exists_shiftedLaurentFactorialArithmetic_of_wideNumerator
    (e : K →+* κ) (y : K⸨X⸩) (u : WidePunctured)
    (hReal : wideLaurentTaylor u = laurentSeriesMap e y) :
    ∃ m, HasWideEArithmetic (shiftedLaurentFactorialCoefficients e m y) := by
  obtain ⟨f, hf, m, hNumerator⟩ := u.property
  have ⟨a, _, ha, _, hArithmetic, _⟩ := hf
  exact ⟨m, (shiftedLaurentFactorialCoefficients_eq_of_numerator
    e y u hReal hf m hNumerator ha).symm ▸ hArithmetic⟩

end EValuesFactorization
