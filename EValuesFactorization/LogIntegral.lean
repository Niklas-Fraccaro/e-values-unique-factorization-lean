import LogJetLCMExponential
import Stage41StrictSeriesRealization
import WideE.Closure

/-! The strict E-function in Lemma 16, with factorial coefficients 0 and 1/n. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit
open scoped BigOperators

local notation "k" => StrictEUnit.AlgebraicComplex

def logIntegralCoefficient (n : ℕ) : k := (n : k)⁻¹

theorem logIntegralCoefficient_arithmetic : HasStrictEArithmetic logIntegralCoefficient := by
  refine ⟨16, by norm_num, ?_, logJetLCM, logJetLCM_pos, ?_, ?_⟩
  · intro σ n
    simp only [logIntegralCoefficient, map_inv₀, map_natCast]
    have hpow : (1 : ℝ) ≤ 16 ^ (n + 1) := one_le_pow₀ (by norm_num)
    cases n with
    | zero => simp
    | succ n =>
      rw [norm_inv, Complex.norm_natCast]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)).trans hpow
  · intro n
    exact (logJetLCM_real_le_sixteen_pow n).trans (pow_le_pow_right₀ (by norm_num) n.le_succ)
  · intro N j hj
    by_cases h : j = 0
    · subst j
      simpa [logIntegralCoefficient] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
    · have hp := Nat.pos_of_ne_zero h
      simpa [logIntegralCoefficient, div_eq_mul_inv] using
        (integral_nat_quotient_of_dvd (K := ℂ) (logJetLCM N) j hp (logJetLCM_dvd N j hp hj))

private theorem derivative_factorialSeries (a : ℕ → k) :
    PowerSeries.derivative k (stage41_strictFormalSeries a) =
      stage41_strictFormalSeries (fun n => a (n + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative, stage41_coeff_strictFormalSeries, stage41_coeff_strictFormalSeries,
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  rw [mul_comm (↑(n + 1) : k), ← div_div]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

local notation "D" => PowerSeries.derivative k
local notation "G" => stage41_strictFormalSeries logIntegralCoefficient
local notation "F" => stage41_strictFormalSeries (fun _ => (1 : k))

/-- The formal identity z g'(z) = exp(z) - 1. -/
theorem logIntegral_X_mul_derivative :
    (PowerSeries.X : PowerSeries k) * D G = F - 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul, stage41_strictFormalSeries]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, derivative_factorialSeries, map_sub,
      stage41_coeff_strictFormalSeries, stage41_coeff_strictFormalSeries, PowerSeries.coeff_one]
    simp [logIntegralCoefficient, Nat.factorial_succ, Nat.cast_mul, ← div_div, one_div]

theorem logIntegralCoefficient_formalODE : Stage41IsStrictESeries logIntegralCoefficient := by
  let p : Fin 4 → Polynomial k := ![0, -1, 2 - Polynomial.X, Polynomial.X]
  refine ⟨logIntegralCoefficient_arithmetic, 3, p, ⟨3, ?_⟩, ?_⟩
  · simp [p]
  · have e : D F = F := derivative_factorialSeries _
    have h₁ : D ((PowerSeries.X : PowerSeries k) * D G) = F := by
      rw [logIntegral_X_mul_derivative, map_sub, Derivation.map_one_eq_zero, sub_zero, e]
    have h₂ : D (D ((PowerSeries.X : PowerSeries k) * D G)) = F := by rw [h₁, e]
    have hd : D (D ((PowerSeries.X : PowerSeries k) * D G)) -
        D ((PowerSeries.X : PowerSeries k) * D G) = 0 := sub_eq_zero.mpr (h₂.trans h₁.symm)
    simp only [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul,
      mul_one, one_mul, map_add] at hd
    simp [p, Fin.sum_univ_succ, Function.iterate_succ_apply']
    rw [show ((↑(2 : Polynomial k) : PowerSeries k)) = 2 from
      map_ofNat Polynomial.coeToPowerSeries.ringHom 2]
    convert hd using 1
    ring

/-- The function `g(z) = ∑ (n ≥ 1), z^n / (n · n!)` is a strict E-function. -/
def logIntegral : ℂ → ℂ := stage41_strictSeriesFunction logIntegralCoefficient

theorem logIntegral_isStrictEFunction : IsStrictEFunction logIntegral :=
  stage41_strictSeries_isStrictEFunction logIntegralCoefficient_formalODE

theorem logIntegral_isWideEFunction : WideE.IsWideEFunction logIntegral :=
  WideE.isWideEFunction_of_strict logIntegral_isStrictEFunction

end

end EValuesFactorization
