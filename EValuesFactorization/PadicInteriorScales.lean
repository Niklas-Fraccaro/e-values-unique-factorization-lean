import EValuesFactorization.PadicFiniteExtension
import Mathlib.Analysis.SpecificLimits.Basic

/-! Interior disks approaching the unit disk can be rescaled over finite p-adic extensions. -/

noncomputable section

open Filter
open scoped Topology NNReal

namespace EValuesFactorization

/-- Interior logarithmic radii realized by roots of the rational prime. -/
def padicInteriorLogRadius (p n : ℕ) : ℝ := -Real.log (p : ℝ) / (n + 1 : ℝ)

theorem tendsto_padicInteriorLogRadius_zero (p : ℕ) :
    Tendsto (padicInteriorLogRadius p) atTop (𝓝 0) := by
  have h := tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [padicInteriorLogRadius, div_eq_mul_inv, Function.comp_def, Nat.cast_add, Nat.cast_one, mul_zero] using
    (tendsto_const_nhds (x := -Real.log (p : ℝ))).mul h

theorem padicInteriorLogRadius_neg {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicInteriorLogRadius p n < 0 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos h)) (by positivity)

theorem nnnorm_eq_padicInteriorRadius_of_pow_eq_prime (p : ℕ) [Fact p.Prime]
    {L : Type*} [NontriviallyNormedField L] [NormedAlgebra ℚ_[p] L]
    {a : L} {n : ℕ} (ha : a ^ (n + 1) = (p : L)) :
    ‖a‖₊ = (Real.exp (padicInteriorLogRadius p n)).toNNReal := by
  have hp : p.Prime := Fact.out
  have hNormP : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap', padicNormE.norm_p]
  have ha₀ : a ≠ 0 := by
    intro h
    have hP : (p : L) = 0 := by
      rw [h, zero_pow (Nat.succ_ne_zero n)] at ha
      exact ha.symm
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.pos)
    rw [hP, norm_zero] at hNormP
    exact this.ne' hNormP.symm
  have hNorm : ‖a ^ (n + 1)‖ = ‖(p : L)‖ := congrArg (fun x : L => ‖x‖) ha
  rw [norm_pow, hNormP] at hNorm
  have hLog := congrArg Real.log hNorm
  rw [Real.log_pow, Real.log_inv] at hLog
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  apply Real.log_injOn_pos (norm_pos_iff.mpr ha₀) (Real.exp_pos _)
  rw [Real.log_exp, padicInteriorLogRadius]
  apply (eq_div_iff (show (n + 1 : ℝ) ≠ 0 by positivity)).mpr
  simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hLog

end EValuesFactorization
