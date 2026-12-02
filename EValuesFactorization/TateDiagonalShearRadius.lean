import EValuesFactorization.AnalyticRegularSingularShearing
import EValuesFactorization.MonomialShiftRadius
import EValuesFactorization.TateEulerGaugeRestriction

/-! Analytic residue shearing preserves the capped ordinary and generic radii. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

section LocalUnit

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] {d : ℕ}

omit [IsUltrametricDist E] in
private theorem constantCoeff_centerCoordinate (t : E) :
    PowerSeries.constantCoeff E (PowerSeries.C E t + PowerSeries.X) = t := by simp

omit [IsUltrametricDist E] in
private def diagonalCenterCoordinateUnit {t : E} (ht : t ≠ 0) (k : Fin d → ℕ) :
    (Matrix (Fin d) (Fin d) E⟦X⟧)ˣ := by
  let x := PowerSeries.C E t + PowerSeries.X
  have hx : PowerSeries.constantCoeff E x ≠ 0 := (constantCoeff_centerCoordinate t).symm ▸ ht
  refine ⟨Matrix.diagonal (fun i => x ^ k i), Matrix.diagonal (fun i => x⁻¹ ^ k i), ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    have h : x * x⁻¹ = 1 := by rw [mul_comm, PowerSeries.inv_mul_cancel x hx]
    simp only [← mul_pow, h, one_pow, Matrix.diagonal_one]
  · rw [Matrix.diagonal_mul_diagonal]
    simp only [← mul_pow, PowerSeries.inv_mul_cancel x hx, one_pow, Matrix.diagonal_one]

private theorem le_matrixPowerSeriesRadius_diagonalCenterCoordinateUnit_inv {t : E} (ht : t ≠ 0)
    (k : Fin d → ℕ) :
    (‖t‖₊ : ℝ≥0∞) ≤ matrixPowerSeriesRadius
      (↑(diagonalCenterCoordinateUnit ht k)⁻¹ : Matrix (Fin d) (Fin d) E⟦X⟧) := by
  let x := PowerSeries.C E t + PowerSeries.X
  have h₀ : PowerSeries.constantCoeff E x ≠ 0 := (constantCoeff_centerCoordinate t).symm ▸ ht
  have hx : (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius x⁻¹ := by
    apply le_powerSeriesRadius_inv_of_dominantConstant x ‖t‖₊ h₀
    intro n
    rw [constantCoeff_centerCoordinate]
    change ‖PowerSeries.coeff E n (PowerSeries.C E t + PowerSeries.X)‖₊ * ‖t‖₊ ^ n ≤ ‖t‖₊
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    by_cases h0 : n = 0
    · subst n; simp
    by_cases h1 : n = 1
    · subst n; simp
    · simp [h0, h1]
  have hPow (n : ℕ) : (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (x⁻¹ ^ n) := by
    induction n with
    | zero => rw [pow_zero, ← map_one (PowerSeries.C E), powerSeriesRadius_C]; exact le_top
    | succ n ih =>
        rw [pow_succ]
        exact (le_min ih hx).trans (min_le_powerSeriesRadius_mul _ _)
  refine le_iInf fun i => le_iInf fun j => ?_
  change (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (Matrix.diagonal (fun i => x⁻¹ ^ k i) i j)
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact hPow _
  · rw [Matrix.diagonal_apply_ne _ hij, powerSeriesRadius_zero]
    exact le_top

end LocalUnit

namespace TateDisk

universe u v

variable {K : Type u} {E : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

omit [CompleteSpace K] in
private theorem capped_gaussEulerRadius_eq_of_coordinate_diagonal_transport {t : E}
    (ht : IsGaussPoint (K := K) r t)
    (A B : Matrix (Fin d) (Fin d) (TateDisk K r)) (k : Fin d → ℕ)
    (hTransport :
      let D : Matrix (Fin d) (Fin d) (TateDisk K r) := Matrix.diagonal fun i => coordinate r ^ k i
      D.map euler + D * A = B * D) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht B)) =
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht A)) := by
  let D : Matrix (Fin d) (Fin d) (TateDisk K r) := Matrix.diagonal fun i => coordinate r ^ k i
  have hCoord : taylor r (translateToGaussPoint ht (coordinate r)) = PowerSeries.C E t + PowerSeries.X := by
    change taylor r (translateToGaussPoint ht ((show GaussPolynomial K r from Polynomial.X) : TateDisk K r)) = _
    rw [taylor_translateToGaussPoint_coe]
    change (↑(Polynomial.taylor t ((Polynomial.X : K[X]).map (algebraMap K E))) : E⟦X⟧) = _
    rw [Polynomial.map_X, Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]
  have ht₀ : t ≠ 0 := by
    intro h
    have hn := ht.nnnorm_eq
    rw [h, nnnorm_zero] at hn
    exact (Fact.out : 0 < r).ne' hn.symm
  let U := diagonalCenterCoordinateUnit ht₀ k
  have hU : (U : Matrix (Fin d) (Fin d) E⟦X⟧) =
      ((taylor r).comp (translateToGaussPoint ht)).mapMatrix D := by
    ext i j : 1
    let τ := (taylor r).comp (translateToGaussPoint ht)
    change Matrix.diagonal (fun i => (PowerSeries.C E t + PowerSeries.X) ^ k i) i j =
      τ (Matrix.diagonal (fun i => coordinate r ^ k i) i j)
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, map_pow]
      rw [show τ (coordinate r) = PowerSeries.C E t + PowerSeries.X from hCoord]
    · simp [hij]
  have hUi : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (↑U⁻¹ : Matrix (Fin d) (Fin d) E⟦X⟧) := by
    rw [← ht.nnnorm_eq]
    exact le_matrixPowerSeriesRadius_diagonalCenterCoordinateUnit_inv ht₀ k
  exact capped_gaussEulerRadius_eq_of_analytic_transport ht A B D hTransport U hU hUi

set_option maxHeartbeats 1700000 in
/-- A fixed analytic residue shift preserves the capped Gauss radius on every
smaller concentric disk as well as the capped ordinary radius. -/
theorem exists_analyticEulerConnection_shift_residue_preserves_radii_on_disks
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (M : Matrix (Fin d) (Fin d) K) (k : Fin d → ℕ)
    (hM : ∀ i j, k i ≠ k j → M i j = 0)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    ∃ (G' : Matrix (Fin d) (Fin d) (TateDisk K r)) (Z : Matrix (Fin d) (Fin d) K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      Z.map powerSeriesEuler = (taylor r).mapMatrix G' * Z -
        Z * (PowerSeries.C K).mapMatrix (M - diagonalExponentShift k) ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius Z) = min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) ∧
      ∀ {s : ℝ≥0} [Fact (0 < s)] (hs : s ≤ r) {L : Type v}
        [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [Algebra K L] [CharZero L]
        {t : L} (ht : IsGaussPoint (K := K) s t),
        let σ := restrict (K := K) hs
        min (s : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht (σ.mapMatrix G'))) =
          min (s : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht (σ.mapMatrix G))) := by
  obtain ⟨H, G', Z, hZ₀, hZ, hEq, hCleared⟩ := exists_analyticEulerConnection_shift_residue G Y M k hM hY hY₀
  let T := taylor (K := K) r
  let P : Matrix (Fin d) (Fin d) (TateDisk K r) := H
  let G₀ := (P.map euler + P * G) * (↑H⁻¹ : Matrix (Fin d) (Fin d) (TateDisk K r))
  let D : Matrix (Fin d) (Fin d) (TateDisk K r) := Matrix.diagonal fun i => coordinate r ^ k i
  let J := (algebraMap K (TateDisk K r)).mapMatrix (diagonalExponentShift k)
  have hG₀ : P.map euler + P * G = G₀ * P := by
    change _ = ((P.map euler + P * G) * (↑H⁻¹ : Matrix (Fin d) (Fin d) (TateDisk K r))) * P
    rw [mul_assoc, show (↑H⁻¹ : Matrix (Fin d) (Fin d) (TateDisk K r)) * P = 1 from H.inv_mul, mul_one]
  have hTD : T.mapMatrix D = diagonalPowerSeries k := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      change T (Matrix.diagonal (fun i => coordinate r ^ k i) i i) = _
      rw [Matrix.diagonal_apply_eq, map_pow, taylor_coordinate, diagonalPowerSeries,
        Matrix.diagonal_apply_eq]
    · change T (Matrix.diagonal (fun i => coordinate r ^ k i) i j) = _
      rw [Matrix.diagonal_apply_ne _ hij, map_zero, diagonalPowerSeries, Matrix.diagonal_apply_ne _ hij]
  have hTJ : T.mapMatrix J = (PowerSeries.C K).mapMatrix (diagonalExponentShift k) :=
    Matrix.ext fun i j => taylor_algebraMap r (diagonalExponentShift k i j)
  have hInjective : Function.Injective (T.mapMatrix : Matrix (Fin d) (Fin d) (TateDisk K r) →+* _) :=
    Matrix.map_injective (taylor_injective r)
  have hDG : D * G' = (G₀ - J) * D := by
    apply hInjective
    rw [map_mul, map_mul, map_sub, hTD, hTJ]
    exact hCleared
  have hDE : D.map euler = J * D := by
    apply hInjective
    have h (A : Matrix (Fin d) (Fin d) (TateDisk K r)) :
        T.mapMatrix (A.map euler) = (T.mapMatrix A).map powerSeriesEuler :=
      Matrix.ext fun i j => taylor_euler (A i j)
    rw [h, map_mul, hTD, hTJ]
    exact euler_diagonalPowerSeries k
  have hTransport : D.map euler + D * G' = G₀ * D := by
    rw [hDE, hDG, sub_mul, ← add_sub_assoc, add_sub_cancel_left]
  refine ⟨G', Z, hZ₀, hEq, ?_, ?_⟩
  · rw [matrixPowerSeriesRadius_eq_of_diagonal_shear k _ _ hZ]
    exact truncate_matrixPowerSeriesRadius_eq_of_analyticGauge H Y
  · intro s hPos hs L hField hUltra hComplete hAlgebra hCharZero t ht
    let σ := restrict (K := K) hs
    have hD' : σ.mapMatrix D = Matrix.diagonal (fun i => coordinate s ^ k i) := by
      have hCoord : σ (coordinate r) = coordinate s :=
        restrict_coe hs (show GaussPolynomial K r from Polynomial.X)
      ext i j : 1
      change σ (D i j) = _
      by_cases hij : i = j
      · subst j
        simp only [D, Matrix.diagonal_apply_eq, map_pow, hCoord]
      · simp only [D, Matrix.diagonal_apply_ne _ hij, map_zero]
    have hTransport' := restrict_euler_transport hs G' G₀ D hTransport
    change (σ.mapMatrix D).map euler + σ.mapMatrix D * σ.mapMatrix G' =
      σ.mapMatrix G₀ * σ.mapMatrix D at hTransport'
    rw [hD'] at hTransport'
    have hGen₀ := capped_gaussEulerRadius_eq_of_analytic_gauge_restrict hs ht G G₀ H hG₀
    have hGen₁ := capped_gaussEulerRadius_eq_of_coordinate_diagonal_transport ht
      (σ.mapMatrix G') (σ.mapMatrix G₀) k hTransport'
    exact hGen₁.symm.trans hGen₀

set_option maxHeartbeats 900000 in
/-- The analytic residue shift preserves the capped ordinary and Gauss radii
at the original disk radius. -/
theorem exists_analyticEulerConnection_shift_residue_preserves_radii {t : E}
    (ht : IsGaussPoint (K := K) r t)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (M : Matrix (Fin d) (Fin d) K) (k : Fin d → ℕ)
    (hM : ∀ i j, k i ≠ k j → M i j = 0)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    ∃ (G' : Matrix (Fin d) (Fin d) (TateDisk K r)) (Z : Matrix (Fin d) (Fin d) K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      Z.map powerSeriesEuler = (taylor r).mapMatrix G' * Z -
        Z * (PowerSeries.C K).mapMatrix (M - diagonalExponentShift k) ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius Z) = min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G')) =
        min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G)) := by
  obtain ⟨G', Z, hZ₀, hZ, hOrd, hGen⟩ :=
    exists_analyticEulerConnection_shift_residue_preserves_radii_on_disks.{u, v} G Y M k hM hY hY₀
  refine ⟨G', Z, hZ₀, hZ, hOrd, ?_⟩
  simpa only [restrict_self_eq, RingHom.mapMatrix_id, RingHom.id_apply] using hGen (le_refl r) ht

end TateDisk
end EValuesFactorization
