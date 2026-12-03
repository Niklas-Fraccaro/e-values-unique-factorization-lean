import EValuesFactorization.IntegralEulerFrobeniusDescent
import EValuesFactorization.QuantitativeTateEulerGauge
import EValuesFactorization.AnalyticEulerReductionNormalization

/-! A quantitative Frobenius step for a nilpotent analytic Euler system. -/

noncomputable section

open StrictEUnit Polynomial
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

set_option maxHeartbeats 2100000 in
/-- Norm adjustment followed by Frobenius descent shortens each formal
solution prefix to its length divided by `p`. The cost of the norm adjustment
is `C^d`, where `C` bounds the original connection in rank `d+1`. The new
connection has coefficient bounds `p` and the new solution retains radius
at least one. -/
theorem exists_nilpotentEulerFrobenius_prefix_descent_of_taylor
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hNil : IsNilpotent M)
    (hY₀ : (evalAtZero 1).mapMatrix (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) = 1)
    (hY : (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)).map euler =
      G * (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) -
      (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) *
        (algebraMap K (TateDisk K 1)).mapMatrix M)
    {C : ℝ} (hC : 1 ≤ C) (hG : ∀ i j, ‖G i j‖ ≤ C) :
    ∃ (B Z : Matrix (Fin (d + 1)) (Fin (d + 1)) K⟦X⟧)
      (N : Matrix (Fin (d + 1)) (Fin (d + 1)) K),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      Z.map powerSeriesEuler = B * Z - Z * (PowerSeries.C K).mapMatrix N ∧
      IsNilpotent N ∧ 1 ≤ matrixPowerSeriesRadius Z ∧
      (∀ m i j, ‖PowerSeries.coeff K m (B i j)‖ ≤ p) ∧
      ∀ (n : ℕ) (D : ℝ), 0 ≤ D →
        (∀ m ≤ n / p, ∀ i j, ‖PowerSeries.coeff K m (Z i j)‖ ≤ D) →
        ∀ m ≤ n, ∀ i j,
          ‖PowerSeries.coeff K m (taylor 1 ((Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) i j))‖ ≤ C ^ d * D := by
  let J := Fin (d + 1)
  let τ : Matrix J J (TateDisk K 1) →+* Matrix J J K⟦X⟧ := (taylor 1).mapMatrix
  let c : Matrix J J K →+* Matrix J J K⟦X⟧ := (PowerSeries.C K).mapMatrix
  let Y₀ : Matrix J J K⟦X⟧ := τ Y
  obtain ⟨e, he⟩ := hNil
  obtain ⟨U, A, hU, hA, hUNorm, hUiNorm⟩ :=
    exists_integral_analyticEulerGauge_of_nilpotent_reduction p G Y M hY he hC hG
  have hY₀' : (PowerSeries.constantCoeff K).mapMatrix Y₀ = 1 := by
    rw [← hY₀]
    exact Matrix.ext fun i j => constantCoeff_taylor 1 ((Y : Matrix J J (TateDisk K 1)) i j)
  have hY' : Y₀.map powerSeriesEuler = τ G * Y₀ - Y₀ * c M := by
    have h := congrArg τ hY
    have hδ : τ ((Y : Matrix J J (TateDisk K 1)).map euler) = Y₀.map powerSeriesEuler :=
      Matrix.ext fun i j => taylor_euler ((Y : Matrix J J (TateDisk K 1)) i j)
    have hConst : τ ((algebraMap K (TateDisk K 1)).mapMatrix M) = c M :=
      Matrix.ext fun i j => taylor_algebraMap 1 (M i j)
    change τ ((Y : Matrix J J (TateDisk K 1)).map euler) =
      τ (G * (Y : Matrix J J (TateDisk K 1)) - (Y : Matrix J J (TateDisk K 1)) *
        (algebraMap K (TateDisk K 1)).mapMatrix M) at h
    rw [map_sub, map_mul, map_mul, hδ, hConst] at h
    exact h
  obtain ⟨W, N, hRecon, hW₀, hW, hN, hR⟩ :=
    exists_normalized_reduction_with_reconstruction_of_analytic_gauge G A U Y₀ M hU hY₀' hY'
  have hNilN : IsNilpotent N := by
    have hChar : M.charpoly = X ^ Fintype.card J :=
      sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (M.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨e, he⟩))
    have h := N.aeval_self_charpoly
    rw [hN, hChar, map_pow, aeval_X] at h
    exact ⟨_, h⟩
  have hWRadius : 1 ≤ matrixPowerSeriesRadius W := by
    have hYR := le_matrixPowerSeriesRadius_taylorMapMatrix (Y : Matrix J J (TateDisk K 1))
    change (↑(1 : ℝ≥0) : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y₀ at hYR
    have hOne := (min_eq_left hYR)
    rw [hOne] at hR
    exact hR.ge.trans (min_le_right _ _)
  have hAnorm (m : ℕ) (i j : J) : ‖PowerSeries.coeff K m ((τ A) i j)‖ ≤ 1 := by
    have h := weighted_taylor_coeff_le 1 (A i j) m
    simpa only [NNReal.coe_one, one_pow, mul_one] using h.trans (hA i j)
  obtain ⟨B, hZ₀, hZEuler, hZNil, hBNorm, hPrefix⟩ :=
    exists_integralEulerFrobenius_prefix_descent p (τ A) W N hNilN hW₀ hW hAnorm
  let Z := W.map (downsamplePowerSeries p)
  have hp := (Fact.out : p.Prime).pos
  have hZRadius : 1 ≤ matrixPowerSeriesRadius Z := by
    refine le_iInf fun i => le_iInf fun j => ?_
    have h := pow_le_pow_left' (hWRadius.trans (matrixPowerSeriesRadius_le_entry W i j)) p
    rw [one_pow] at h
    exact h.trans (powerSeriesRadius_pow_le_downsample hp (W i j))
  let P := Units.map (evalAtZero (K := K) 1).mapMatrix.toMonoidHom U
  let Ui := (↑U⁻¹ : Matrix J J (TateDisk K 1))
  have hP (i j : J) : ‖(↑P⁻¹ : Matrix J J K) i j‖ ≤ 1 := by
    have h := (weighted_taylor_coeff_le 1 (Ui i j) 0).trans (hUiNorm i j)
    rw [NNReal.coe_one, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_taylor] at h
    exact h
  have hPNorm (m : ℕ) (i j : J) : ‖PowerSeries.coeff K m ((c ↑P⁻¹) i j)‖ ≤ 1 := by
    change ‖PowerSeries.coeff K m (PowerSeries.C K ((↑P⁻¹ : Matrix J J K) i j))‖ ≤ 1
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact hP i j
    · simp
  have hU' (m : ℕ) (i j : J) :
      ‖PowerSeries.coeff K m ((τ (U : Matrix J J (TateDisk K 1))) i j)‖ ≤ C ^ d := by
    have h := weighted_taylor_coeff_le 1 ((U : Matrix J J (TateDisk K 1)) i j) m
    simpa only [NNReal.coe_one, one_pow, mul_one] using h.trans (hUNorm i j)
  refine ⟨B, Z, (p : K)⁻¹ • N, hZ₀, hZEuler, hZNil, hZRadius, hBNorm, ?_⟩
  intro n D hD hZ m hm i j
  change ‖PowerSeries.coeff K m (Y₀ i j)‖ ≤ _
  change Y₀ = τ (U : Matrix J J (TateDisk K 1)) * W * c ↑P⁻¹ at hRecon
  rw [hRecon]
  have hC₀ : 0 ≤ C ^ d := pow_nonneg (zero_le_one.trans hC) _
  simpa only [mul_one] using norm_coeff_matrix_mul_le_of_prefix _ _ (mul_nonneg hC₀ hD) zero_le_one
    (norm_coeff_matrix_mul_le_of_prefix _ _ hC₀ hD
      (fun a _ => hU' a) (hPrefix n D hD hZ)) (fun a _ => hPNorm a) m hm i j

end EValuesFactorization.TateDisk
