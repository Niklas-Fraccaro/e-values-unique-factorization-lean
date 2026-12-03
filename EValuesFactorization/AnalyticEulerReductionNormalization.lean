import EValuesFactorization.TateFractionCyclicVector
import EValuesFactorization.ChristolGaussGauge
import EValuesFactorization.TateEulerFallingConnection
import FundamentalMatrixConstants
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Analytic Euler gauges transport normalized regular-singular reductions. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal Polynomial PowerSeries

namespace EValuesFactorization

/-- Inverting a transport interchanges the two connections. -/
theorem matrixDerivative_inv_transport {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [Fintype ι] [DecidableEq ι] (δ : Derivation K R R)
    (U : (Matrix ι ι R)ˣ) (A B : Matrix ι ι R)
    (hU : matrixDerivative δ (U : Matrix ι ι R) + (U : Matrix ι ι R) * A =
      B * (U : Matrix ι ι R)) :
    matrixDerivative δ (↑U⁻¹ : Matrix ι ι R) + (↑U⁻¹ : Matrix ι ι R) * B =
      A * (↑U⁻¹ : Matrix ι ι R) := by
  let P : Matrix ι ι R := U
  let Q : Matrix ι ι R := ↑U⁻¹
  have hPQ : P * Q = 1 := U.mul_inv
  have hD := matrixDerivative_mul δ P Q
  rw [hPQ, matrixDerivative_one] at hD
  have hNeg : P * matrixDerivative δ Q = -(matrixDerivative δ P * Q) :=
    add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using hD.symm)
  have hB := congrArg (fun M : Matrix ι ι R => M * Q) hU
  change (matrixDerivative δ P + P * A) * Q = (B * P) * Q at hB
  rw [add_mul, mul_assoc B, hPQ, mul_one] at hB
  apply U.isUnit.mul_left_cancel
  change P * (matrixDerivative δ Q + Q * B) = P * (A * Q)
  rw [mul_add, hNeg, ← mul_assoc P Q, hPQ, one_mul, ← hB, mul_assoc P]
  abel

/-- The residue polynomial is unchanged by conjugation by a unit matrix. -/
theorem matrix_charpoly_inv_conj {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι K)ˣ) (M : Matrix ι ι K) :
    ((↑U⁻¹ : Matrix ι ι K) * M * (U : Matrix ι ι K)).charpoly = M.charpoly := by
  let c : Matrix ι ι K →+* Matrix ι ι K[X] := Polynomial.C.mapMatrix
  let P := c (↑U⁻¹ : Matrix ι ι K)
  let Q := c (U : Matrix ι ι K)
  let X := Matrix.scalar ι (Polynomial.X : K[X])
  have hPQ : P * Q = 1 := by
    change c _ * c _ = 1
    rw [← map_mul, U.inv_mul, map_one]
  have hComm : X * P = P * X :=
    Matrix.scalar_commute Polynomial.X (fun z => Commute.all _ z) P
  change Matrix.det (X - c ((↑U⁻¹ : Matrix ι ι K) * M * (U : Matrix ι ι K))) = Matrix.det (X - c M)
  rw [map_mul, map_mul]
  change Matrix.det (X - P * c M * Q) = Matrix.det (X - c M)
  have hX : P * X * Q = X := by rw [← hComm, mul_assoc, hPQ, mul_one]
  calc
    _ = Matrix.det (P * (X - c M) * Q) := by rw [mul_sub, sub_mul, hX]
    _ = Matrix.det (P * Q) * Matrix.det (X - c M) := by
      simp only [Matrix.det_mul]
      ring
    _ = _ := by rw [hPQ, Matrix.det_one, one_mul]

namespace TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

set_option maxHeartbeats 2400000 in
/-- An analytic unit transport preserves the centered radius and the
characteristic polynomial of the normalized ordinary residue. The normalized
reduction reconstructs the original by the gauge and the inverse of its
constant coefficient. -/
theorem exists_normalized_reduction_with_reconstruction_of_analytic_gauge
    (A F : Matrix (Fin d) (Fin d) (TateDisk K r))
    (U : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (M : Matrix (Fin d) (Fin d) K)
    (hU : (U : Matrix (Fin d) (Fin d) (TateDisk K r)).map euler +
      (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * F =
        A * (U : Matrix (Fin d) (Fin d) (TateDisk K r)))
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix A * Y - Y * (PowerSeries.C K).mapMatrix M) :
    let P := Units.map (evalAtZero (K := K) r).mapMatrix.toMonoidHom U
    ∃ (W : Matrix (Fin d) (Fin d) K⟦X⟧) (N : Matrix (Fin d) (Fin d) K),
      Y = (taylor r).mapMatrix (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * W *
        (PowerSeries.C K).mapMatrix (↑P⁻¹ : Matrix (Fin d) (Fin d) K) ∧
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      W.map powerSeriesEuler = (taylor r).mapMatrix F * W - W * (PowerSeries.C K).mapMatrix N ∧
      N.charpoly = M.charpoly ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius W) = min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) := by
  let T : Matrix (Fin d) (Fin d) (TateDisk K r) →+* Matrix (Fin d) (Fin d) K⟦X⟧ :=
    (taylor (K := K) r).mapMatrix
  let C : Matrix (Fin d) (Fin d) K →+* Matrix (Fin d) (Fin d) K⟦X⟧ :=
    (PowerSeries.C K).mapMatrix
  let c : Matrix (Fin d) (Fin d) K⟦X⟧ →+* Matrix (Fin d) (Fin d) K :=
    (PowerSeries.constantCoeff K).mapMatrix
  let o : Matrix (Fin d) (Fin d) (TateDisk K r) →+* Matrix (Fin d) (Fin d) K :=
    (evalAtZero (K := K) r).mapMatrix
  let P := Units.map o.toMonoidHom U
  let V : Matrix (Fin d) (Fin d) (TateDisk K r) := ↑U⁻¹
  let Q := Units.map T.toMonoidHom U⁻¹
  let R := Units.map C.toMonoidHom P
  let S : Matrix (Fin d) (Fin d) K⟦X⟧ := R
  let W := T V * Y * S
  let N := (↑P⁻¹ : Matrix (Fin d) (Fin d) K) * M * (P : Matrix (Fin d) (Fin d) K)
  let δ : Derivation K (TateDisk K r) (TateDisk K r) :=
    coordinate (K := K) r • ordinaryDerivation (K := K) (r := r)
  have hEuler (H : Matrix (Fin d) (Fin d) (TateDisk K r)) :
      matrixDerivative δ H = H.map euler := by
    ext i j : 1
    change δ (H i j) = coordinate r * derivative (H i j)
    rw [show δ = coordinate (K := K) r • ordinaryDerivation (K := K) (r := r) from rfl,
      Derivation.smul_apply, smul_eq_mul]
    rfl
  have hV : V.map euler + V * A = F * V := by
    rw [← hEuler] at hU ⊢
    exact matrixDerivative_inv_transport δ U F A hU
  have hVmap : (T V).map powerSeriesEuler = T F * T V - T V * T A := by
    have hD : T (V.map euler) = (T V).map powerSeriesEuler :=
      Matrix.ext fun i j => taylor_euler (V i j)
    have h := congrArg T hV
    change T (V.map euler + V * A) = T (F * V) at h
    rw [map_add, map_mul, map_mul, hD] at h
    exact eq_sub_of_add_eq h
  have hS : S.map powerSeriesEuler = 0 := by
    ext i j : 1
    simp [S, R, C, powerSeriesEuler]
  have hCN : C M * S = S * C N := by
    change C M * C (P : Matrix (Fin d) (Fin d) K) =
      C (P : Matrix (Fin d) (Fin d) K) * C N
    rw [← map_mul, ← map_mul]
    congr 1
    change _ = (P : Matrix (Fin d) (Fin d) K) *
      ((↑P⁻¹ : Matrix (Fin d) (Fin d) K) * M * (P : Matrix (Fin d) (Fin d) K))
    rw [← mul_assoc, ← mul_assoc, P.mul_inv, one_mul]
  have hW : W.map powerSeriesEuler = T F * W - W * C N := by
    change (T V * Y * S).map powerSeriesEuler = _
    rw [powerSeriesEuler_matrix_mul, powerSeriesEuler_matrix_mul, hS, mul_zero, add_zero,
      hVmap, hY]
    change ((T F * T V - T V * T A) * Y + T V * (T A * Y - Y * C M)) * S =
      T F * (T V * Y * S) - (T V * Y * S) * C N
    have h : (T F * T V - T V * T A) * Y + T V * (T A * Y - Y * C M) =
        T F * (T V * Y) - T V * (Y * C M) := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [h, sub_mul]
    simp only [mul_assoc, hCN]
  have hV₀ : c (T V) = (↑P⁻¹ : Matrix (Fin d) (Fin d) K) :=
    Matrix.ext fun i j => constantCoeff_taylor r (V i j)
  have hS₀ : c S = (P : Matrix (Fin d) (Fin d) K) :=
    Matrix.ext fun i j => PowerSeries.constantCoeff_C ((P : Matrix (Fin d) (Fin d) K) i j)
  have hW₀ : c W = 1 := by
    change c (T V * Y * S) = 1
    rw [map_mul, map_mul, hV₀, hS₀, hY₀, mul_one, P.inv_mul]
  refine ⟨W, N, ?_, hW₀, hW, matrix_charpoly_inv_conj P M, ?_⟩
  · have hTU : T (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * T V = 1 := by
      rw [← map_mul]
      change T ((U : Matrix (Fin d) (Fin d) (TateDisk K r)) * (↑U⁻¹ : Matrix (Fin d) (Fin d) (TateDisk K r))) = _
      rw [U.mul_inv, map_one]
    have hSC : S * C (↑P⁻¹ : Matrix (Fin d) (Fin d) K) = 1 := by
      change C (P : Matrix (Fin d) (Fin d) K) * C (↑P⁻¹ : Matrix (Fin d) (Fin d) K) = _
      rw [← map_mul, P.mul_inv, map_one]
    change Y = T (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * (T V * Y * S) * C ↑P⁻¹
    rw [← mul_assoc, ← mul_assoc, hTU, one_mul, mul_assoc, hSC, mul_one]
  · exact truncate_matrixPowerSeriesRadius_eq_of_gauge (r : ℝ≥0∞) Q R Y
      (le_matrixPowerSeriesRadius_taylorMapMatrix V)
      (le_matrixPowerSeriesRadius_taylorMapMatrix (U : Matrix (Fin d) (Fin d) (TateDisk K r)))
      (by change _ ≤ matrixPowerSeriesRadius (C ↑P); rw [matrixPowerSeriesRadius_const]; exact le_top)
      (by change _ ≤ matrixPowerSeriesRadius (C ↑P⁻¹); rw [matrixPowerSeriesRadius_const]; exact le_top)

/-- An analytic unit transport preserves the centered radius and the
characteristic polynomial of the normalized ordinary residue. -/
theorem exists_normalized_reduction_of_analytic_gauge
    (A F : Matrix (Fin d) (Fin d) (TateDisk K r))
    (U : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (M : Matrix (Fin d) (Fin d) K)
    (hU : (U : Matrix (Fin d) (Fin d) (TateDisk K r)).map euler +
      (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * F =
        A * (U : Matrix (Fin d) (Fin d) (TateDisk K r)))
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix A * Y - Y * (PowerSeries.C K).mapMatrix M) :
    ∃ (W : Matrix (Fin d) (Fin d) K⟦X⟧) (N : Matrix (Fin d) (Fin d) K),
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      W.map powerSeriesEuler = (taylor r).mapMatrix F * W - W * (PowerSeries.C K).mapMatrix N ∧
      N.charpoly = M.charpoly ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius W) = min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) := by
  obtain ⟨W, N, _, hW₀, hW, hN, hR⟩ :=
    exists_normalized_reduction_with_reconstruction_of_analytic_gauge A F U Y M hU hY₀ hY
  exact ⟨W, N, hW₀, hW, hN, hR⟩

end TateDisk
end EValuesFactorization
