import EValuesFactorization.ChristolRootAverages
import Mathlib.NumberTheory.Padics.AddChar

/-! Evaluation of p-integral exponents at the roots used for weak Frobenius descent. -/

noncomputable section

open Filter
open scoped Topology

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

private theorem primitiveRoot_sub_one_norm_lt_one {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ‖ζ - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  by_contra! h
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hPow : (1 : ℝ) ≤ ‖ζ - 1‖ ^ (p - 1) := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h (p - 1)
  rw [norm_primitiveRoot_sub_one_pow hζ] at hPow
  exact (not_le_of_gt (inv_lt_one_of_one_lt₀ hp')) hPow

/-- Evaluating the binomial series at a primitive pth root of unity sends
an exponent in `pℤₚ + m` to the corresponding power of the root. -/
theorem tsum_mahler_primitiveRoot_sub_one [CompleteSpace K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (x : ℤ_[p]) (m : ℕ) :
    (∑' n, mahler n ((p : ℤ_[p]) * x + (m : ℤ_[p])) • (ζ - 1) ^ n) = ζ ^ m := by
  have hDecay : Tendsto (fun n : ℕ => (ζ - 1) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (primitiveRoot_sub_one_norm_lt_one hζ)
  let χ : AddChar ℤ_[p] K := PadicInt.addChar_of_value_at_one (ζ - 1) hDecay
  have hχ1 : χ 1 = ζ := by
    dsimp only [χ]
    rw [PadicInt.addChar_of_value_at_one_def hDecay]
    ring
  have hNat (n : ℕ) : χ (n : ℤ_[p]) = ζ ^ n := by
    simpa only [nsmul_one, hχ1] using χ.map_nsmul_eq_pow n 1
  have hC : Continuous fun y : ℤ_[p] => χ ((p : ℤ_[p]) * y) :=
    (PadicInt.continuous_addChar_of_value_at_one hDecay).comp
      (continuous_const.mul continuous_id)
  have heq : (fun y : ℤ_[p] => χ ((p : ℤ_[p]) * y)) = (fun _ => 1) :=
    PadicInt.denseRange_natCast.equalizer hC continuous_const (funext fun n => by
      change χ ((p : ℤ_[p]) * (n : ℤ_[p])) = 1
      rw [← Nat.cast_mul, hNat, pow_mul, hζ.pow_eq_one, one_pow])
  have hEval : χ ((p : ℤ_[p]) * x + (m : ℤ_[p])) = ζ ^ m := by
    rw [χ.map_add_eq_mul, congrFun heq x, hNat, one_mul]
  change PadicInt.addChar_of_value_at_one (p := p) (ζ - 1) hDecay
    ((p : ℤ_[p]) * x + (m : ℤ_[p])) =
    ζ ^ m at hEval
  rw [PadicInt.coe_addChar_of_value_at_one hDecay, PadicInt.mahlerSeries_apply hDecay] at hEval
  exact hEval

end EValuesFactorization
