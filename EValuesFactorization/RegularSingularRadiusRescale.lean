import EValuesFactorization.GaussEulerRescale
import EValuesFactorization.RegularSingularRadiusPowerBound

/-! The unit-disk comparison applies at every scale represented in the coefficient field. -/

noncomputable section

open StrictEUnit EValuesFactorization.TateDisk
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  [Fact (0 < (1 : ℝ≥0))] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [FiniteDimensional ℚ_[p] K]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

set_option maxHeartbeats 2300000 in
/-- Rescaling by a coefficient of the disk norm gives the rank-dependent
comparison for the radius divided by the outer disk radius. -/
theorem normalized_genericRadius_pow_le_normalized_reductionRadius
    {a : K} (ha : a ≠ 0) (hr : ‖a‖₊ = r) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {t : E} (ht : IsGaussPoint (K := K) r t)
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K r))
    (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⟦X⟧) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRational : ∀ b ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = b)
    (hInt : ∀ b ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = b) :
    ((min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G))) / (r : ℝ≥0∞)) ^
        ((d + 1) * ((d + 1) * (d + 1))) ≤
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) / (r : ℝ≥0∞) := by
  have hr₁ : r = ‖a‖₊ * (1 : ℝ≥0) := by rw [mul_one, hr]
  let σ := PowerSeries.rescale a
  let G' := (TateDisk.rescale hr₁).mapMatrix G
  let Y' := σ.mapMatrix Y
  have hCoeff₀ (f : K⟦X⟧) : PowerSeries.constantCoeff K (σ f) = PowerSeries.constantCoeff K f := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hY₀' : (PowerSeries.constantCoeff K).mapMatrix Y' = 1 := by
    rw [← hY₀]
    ext i j : 1
    exact hCoeff₀ (Y i j)
  have hEuler (f : K⟦X⟧) : σ (powerSeriesEuler f) = powerSeriesEuler (σ f) := by
    ext n
    simp only [σ, PowerSeries.coeff_rescale, coeff_powerSeriesEuler]
    ring
  have hConst (b : K) : σ (PowerSeries.C K b) = PowerSeries.C K b := by
    ext n
    cases n <;> simp [σ, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  have hG : σ.mapMatrix ((TateDisk.taylor r).mapMatrix G) = (TateDisk.taylor 1).mapMatrix G' :=
    Matrix.ext fun i j => (TateDisk.taylor_rescale hr₁ (G i j)).symm
  have hY' : Y'.map powerSeriesEuler =
      (TateDisk.taylor 1).mapMatrix G' * Y' - Y' * (PowerSeries.C K).mapMatrix M := by
    have hD : σ.mapMatrix (Y.map powerSeriesEuler) = Y'.map powerSeriesEuler :=
      Matrix.ext fun i j => hEuler (Y i j)
    have hC : σ.mapMatrix ((PowerSeries.C K).mapMatrix M) = (PowerSeries.C K).mapMatrix M :=
      Matrix.ext fun i j => hConst (M i j)
    have h := congrArg σ.mapMatrix hY
    change σ.mapMatrix (Y.map powerSeriesEuler) =
      σ.mapMatrix ((TateDisk.taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M) at h
    rw [map_sub, map_mul, map_mul, hD, hG, hC] at h
    exact h
  let S : IntegralTateEulerSystem (K := K) p (d + 1) :=
    ⟨G', Y', M, hY₀', hY', hSplit, hInt⟩
  have hBound := capped_genericRadius_pow_le_capped_reductionRadius_finiteDimensional p S hζ hRational
  have hu := ht.rescale ha hr₁
  have hNorm : ‖algebraMap K E a‖₊ = r := by
    have h := ht (Polynomial.C a)
    simpa only [Polynomial.eval₂_C, gaussNNNorm_C, hr] using h
  have hGeneric : unitDiskAnalyticEulerCappedRadius G' 0 =
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G) / (r : ℝ≥0∞)) := by
    rw [unitDiskAnalyticEulerCappedRadius_eq_unitGauss hu,
      gaussPointEulerFundamentalMatrix_radius_rescale ht ha hr₁ G, hNorm]
  have hOrd : matrixPowerSeriesRadius Y' = matrixPowerSeriesRadius Y / (r : ℝ≥0∞) := by
    rw [matrixPowerSeriesRadius_rescale ha Y, hr]
  have hLimit (b : ℝ≥0∞) : min 1 (b / (r : ℝ≥0∞)) = min (r : ℝ≥0∞) b / (r : ℝ≥0∞) := by
    have h₀ : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (Fact.out : 0 < r).ne'
    have hOne : (r : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ = 1 := by
      rw [← div_eq_mul_inv, ENNReal.div_self h₀ ENNReal.coe_ne_top]
    simp only [div_eq_mul_inv, min_mul, hOne]
  change (unitDiskAnalyticEulerCappedRadius G' 0) ^ _ ≤ min 1 (matrixPowerSeriesRadius Y') at hBound
  rwa [hGeneric, hOrd, hLimit, hLimit] at hBound

end EValuesFactorization
