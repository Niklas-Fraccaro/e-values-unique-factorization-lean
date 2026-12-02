import EValuesFactorization.ChristolAverageConvergence
import EValuesFactorization.FrobeniusGaussTranslation

/-! The affine root displacement on the unit Gauss disk is the factorial radius. -/

noncomputable section

open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {ζ : K}

/-- Every primitive pth root lies at the factorial radius from the identity. -/
theorem nnnorm_primitiveRoot_sub_one_eq_padicFactorialRadius (hζ : IsPrimitiveRoot ζ p) :
    ‖ζ - 1‖₊ = padicFactorialRadius p := by
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply NNReal.eq
  change ‖ζ - 1‖ = (padicFactorialRadius p : ℝ)
  apply (pow_left_inj₀ (norm_nonneg _) (NNReal.coe_nonneg _) (Nat.sub_pos_of_lt hp.one_lt).ne').mp
  rw [norm_primitiveRoot_sub_one_pow hζ, padicFactorialRadius, NNReal.coe_rpow, NNReal.coe_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [show -(1 / ((p : ℝ) - 1)) * ((p : ℝ) - 1) = -1 by
    rw [neg_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hpR.ne')], Real.rpow_neg_one]

end EValuesFactorization
