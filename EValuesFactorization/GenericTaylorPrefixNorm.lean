import EValuesFactorization.GenericRationalGauge

/-! Uniform coefficient bounds for rational Taylor expansions at the unit Gauss point. -/

noncomputable section

open scoped NNReal PowerSeries
open Polynomial

namespace EValuesFactorization

variable {K E : Type*} [NormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [Algebra K E]

/-- Every Taylor coefficient of a rational function at the unit Gauss point
is bounded by the norm of its value at that point. -/
theorem norm_coeff_rationalTaylorAt_le_constant {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (f : RatFunc K) (n : ℕ) :
    ‖PowerSeries.coeff E n (rationalTaylorAt zero_lt_one ht f)‖ ≤
      ‖PowerSeries.constantCoeff E (rationalTaylorAt zero_lt_one ht f)‖ := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) f
  let M := algebraMap K[X] (RatFunc K)
  let τ := rationalTaylorAt zero_lt_one ht
  let U := polynomialTaylorAt t P
  let T := polynomialTaylorAt t Q
  let Z := τ (M P / M Q)
  change ‖PowerSeries.coeff E n Z‖ ≤ ‖PowerSeries.constantCoeff E Z‖
  have hQne : M Q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hTUnit : IsUnit T := by
    change IsUnit (polynomialTaylorAt t Q)
    rw [← rationalTaylorAt_algebraMap zero_lt_one ht Q]
    exact (isUnit_iff_ne_zero.mpr hQne).map τ
  have hT₀ := (isUnit_iff_ne_zero.mp (hTUnit.map (PowerSeries.constantCoeff E)))
  have hClear : T * Z = U := by
    change polynomialTaylorAt t Q * Z = polynomialTaylorAt t P
    rw [← rationalTaylorAt_algebraMap zero_lt_one ht Q, ← rationalTaylorAt_algebraMap zero_lt_one ht P]
    change τ (M Q) * τ (M P / M Q) = τ (M P)
    rw [← map_mul, mul_comm (M Q), div_mul_cancel₀ _ hQne]
  have hZ : Z = T⁻¹ * U := by
    rw [← hClear, ← mul_assoc, PowerSeries.inv_mul_cancel _ hT₀, one_mul]
  have hT (j : ℕ) : ‖PowerSeries.coeff E j T‖₊ ≤ ‖PowerSeries.constantCoeff E T‖₊ := by
    simpa only [one_pow, mul_one] using coeff_polynomialTaylorAt_weight_le ht Q j
  have hU (j : ℕ) : ‖PowerSeries.coeff E j U‖ ≤ ‖PowerSeries.constantCoeff E U‖ := by
    exact NNReal.coe_le_coe.mpr (by
      simpa only [one_pow, mul_one] using coeff_polynomialTaylorAt_weight_le ht P j)
  have hInv (j : ℕ) : ‖PowerSeries.coeff E j T⁻¹‖ ≤ ‖PowerSeries.constantCoeff E T‖⁻¹ := by
    exact NNReal.coe_le_coe.mpr (by
      simpa only [one_pow, mul_one] using
        powerSeries_inv_weightedCoeff_le_of_dominantConstant T 1 hT₀
          (fun k => by simpa only [one_pow, mul_one] using hT k) j)
  have hNorm : ‖PowerSeries.constantCoeff E T‖⁻¹ * ‖PowerSeries.constantCoeff E U‖ =
      ‖PowerSeries.constantCoeff E Z‖ := by
    rw [← hClear, map_mul, norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT₀), one_mul]
  calc
    _ ≤ ‖PowerSeries.constantCoeff E T‖⁻¹ * ‖PowerSeries.constantCoeff E U‖ := by
      rw [hZ, PowerSeries.coeff_mul]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro ij _
      rw [norm_mul]
      exact mul_le_mul (hInv ij.1) (hU ij.2) (norm_nonneg _) (by positivity)
    _ = _ := hNorm

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] {ρ : ℝ≥0}

/-- The value of the rational Taylor expansion at its center is exactly
the canonical embedding in the Gauss completion. -/
theorem constantCoeff_rationalTaylorAt_completedGauss (hρ : 0 < ρ) (f : RatFunc L) :
    PowerSeries.constantCoeff (CompletedGaussField L hρ)
      (rationalTaylorAt hρ (CompletedGaussField.isGaussPoint hρ) f) = completedGaussEmbed hρ f := by
  let M := algebraMap L[X] (RatFunc L)
  let e : RatFunc L →+* CompletedGaussField L hρ := completedGaussEmbed hρ
  let T := (PowerSeries.constantCoeff (CompletedGaussField L hρ)).comp
    (rationalTaylorAt hρ (CompletedGaussField.isGaussPoint (K := L) hρ))
  have hHom : T = e := by
    apply IsLocalization.ringHom_ext (M := nonZeroDivisors L[X])
    apply RingHom.ext
    intro P
    change PowerSeries.constantCoeff _ (rationalTaylorAt hρ (CompletedGaussField.isGaussPoint hρ) (M P)) =
      e (M P)
    rw [rationalTaylorAt_algebraMap, constantCoeff_polynomialTaylorAt]
    let F : L[X] →ₐ[L] CompletedGaussField L hρ :=
      { e.comp M with
        commutes' := fun c => by
          change e (M (Polynomial.C c)) = algebraMap L (CompletedGaussField L hρ) c
          rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
          rfl }
    have hX : F Polynomial.X = CompletedGaussField.point (K := L) hρ := by
      change e (M Polynomial.X) = _
      rw [RatFunc.algebraMap_X]
      rfl
    rw [← hX]
    exact Polynomial.eval₂_algebraMap_X P F
  exact DFunLike.congr_fun hHom f

end EValuesFactorization
