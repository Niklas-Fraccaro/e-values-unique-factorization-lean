import EValuesFactorization.ClearedLaurentEulerGaussGauge
import EValuesFactorization.ClearedLaurentEulerNormalization
import EValuesFactorization.LaurentMatrixRadiusNormalization
import EValuesFactorization.RegularSingularClearedRadiusComparison

/-! The lower radius comparison for a Laurent Frobenius matrix and its inverse. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries NNReal ENNReal Matrix

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι]

private theorem matrixLaurentRadius_transpose (A : Matrix ι ι K⸨X⸩) :
    matrixLaurentRadius Aᵀ = matrixLaurentRadius A := by
  simp only [matrixLaurentRadius, Matrix.transpose_apply]
  exact iInf_comm

private theorem matrixLaurentRadius_eq_of_mul_finiteLaurentUnit
    (L : (Matrix ι ι (LaurentPolynomial K))ˣ) (A : Matrix ι ι K⸨X⸩) :
    matrixLaurentRadius (A * laurentPolynomialToSeries.toRingHom.mapMatrix
      (L : Matrix ι ι (LaurentPolynomial K))) = matrixLaurentRadius A := by
  let P : Matrix ι ι (LaurentPolynomial K) := L
  let Q : Matrix ι ι (LaurentPolynomial K) := ↑L⁻¹
  let V : (Matrix ι ι (LaurentPolynomial K))ˣ :=
    { val := Pᵀ
      inv := Qᵀ
      val_inv := by rw [← Matrix.transpose_mul, show Q * P = 1 from L.inv_mul, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, show P * Q = 1 from L.mul_inv, Matrix.transpose_one] }
  let ψ := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := ι)
  have hψ : (ψ P)ᵀ = ψ Pᵀ := Matrix.ext fun i j => rfl
  change matrixLaurentRadius (A * ψ P) = _
  rw [← matrixLaurentRadius_transpose (A * ψ P), Matrix.transpose_mul, hψ]
  exact (matrixLaurentRadius_eq_of_finiteLaurentUnit_mul V Aᵀ).trans (matrixLaurentRadius_transpose A)

variable [CharZero K] [Fact (0 < (1 : ℝ≥0))]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] {d : ℕ}

set_option maxHeartbeats 2600000 in
/-- For the original Laurent Frobenius matrix, including its inverse,
the ordinary logarithmic defect is bounded by the generic defect with
a constant depending only on the rank. -/
theorem laurentOrdinaryRadius_pos_and_log_defect_le_of_cleared_integral_euler
    (T : K[X]) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : ofPowerSeries ℤ K (T : K⟦X⟧) •
      ((Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩).map laurentEuler +
        (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U *
        (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩))
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hInt : ∀ b ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = b)
    (hRat : ∀ b ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = b) :
    0 < min 1 (min (matrixLaurentRadius (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩))
      (matrixLaurentRadius (↑Y⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩))) ∧
    -Real.log (min 1 (min (matrixLaurentRadius (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩))
      (matrixLaurentRadius (↑Y⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)))).toReal ≤
      (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) *
        (-Real.log (gaussPointMatrixCappedRadius (T * X) U 0).toReal) := by
  obtain ⟨L, U', Z, hZ₀, hFactor, hZ, hGauge⟩ :=
    exists_normalized_clearedLaurentEuler_equation T U Y M hY
  obtain ⟨W, hZW, _, hW⟩ := exists_matrixInverse_radius_ge_of_good_cleared_euler T U' hT₀ hT Z M hZ₀ hZ
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) (LaurentPolynomial K) := L
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) (LaurentPolynomial K) := ↑L⁻¹
  let ψ := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := Fin (d + 1))
  let φ := (ofPowerSeries ℤ K).mapMatrix (m := Fin (d + 1))
  have hZW' : φ Z * φ W = 1 := by rw [← map_mul, hZW, map_one]
  have hPQ' : ψ P * ψ Q = 1 := by rw [← map_mul, show P * Q = 1 from L.mul_inv, map_one]
  have hInv : (↑Y⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) = φ W * ψ Q := by
    apply Y.isUnit.mul_left_cancel
    change (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) *
        (↑Y⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) =
      (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) * (φ W * ψ Q)
    rw [Y.mul_inv, hFactor]
    change 1 = (ψ P * φ Z) * (φ W * ψ Q)
    rw [mul_assoc, ← mul_assoc (φ Z) (φ W), hZW', one_mul, hPQ']
  have hRadius : matrixLaurentRadius (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) =
      matrixPowerSeriesRadius Z := by
    rw [hFactor, matrixLaurentRadius_eq_of_finiteLaurentUnit_mul L, matrixLaurentRadius_ofPowerSeries]
  have hInverseRadius : matrixLaurentRadius (↑Y⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩) =
      matrixPowerSeriesRadius W := by
    rw [hInv, matrixLaurentRadius_eq_of_mul_finiteLaurentUnit L⁻¹, matrixLaurentRadius_ofPowerSeries]
  have hTNe : T ≠ 0 := fun h => by simp [h] at hT₀
  have hGeneric := gaussPointMatrixCappedRadius_eq_of_clearedLaurentEulerGauge 0 T hTNe U U' L hGauge
  rw [hRadius, hInverseRadius, ← min_assoc, min_eq_left hW, hGeneric]
  exact ordinaryRadius_pos_and_log_defect_le_of_cleared_integral_euler p T U' hT₀ hT Z M hZ₀ hZ hSplit hInt hRat

end EValuesFactorization
