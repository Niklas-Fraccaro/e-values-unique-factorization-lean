import EValuesFactorization.FrobeniusPolynomialJetGauge
import EValuesFactorization.RegularSingularShearing
import EValuesFactorization.TateDiskDivision
import EValuesFactorization.TateEulerFallingConnection
import EValuesFactorization.TatePolynomialTaylorSubstitution

/-! Analytic residue shearing with a globally invertible polynomial preparation. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)]

private theorem exists_analyticMatrix_of_diagonal_clearing (k : ι → ℕ)
    (A : Matrix ι ι (TateDisk K r)) (B : Matrix ι ι K⟦X⟧)
    (h : diagonalPowerSeries k * B = (taylor r).mapMatrix A * diagonalPowerSeries k) :
    ∃ B' : Matrix ι ι (TateDisk K r), (taylor r).mapMatrix B' = B := by
  have hEntry (i j : ι) : ∃ b : TateDisk K r, taylor r b = B i j := by
    let a := A i j * coordinate r ^ k j
    have hTaylor : taylor r a = PowerSeries.X ^ k i * B i j := by
      have h₀ := congrArg (fun M : Matrix ι ι K⟦X⟧ => M i j) h
      simp only [diagonalPowerSeries, Matrix.diagonal_mul, Matrix.mul_diagonal,
        RingHom.mapMatrix_apply, Matrix.map_apply] at h₀
      rw [show a = A i j * coordinate r ^ k j from rfl, map_mul, map_pow, taylor_coordinate]
      exact h₀.symm
    have hVan (n : ℕ) (hn : n < k i) : PowerSeries.coeff K n (taylor r a) = 0 := by
      rw [hTaylor, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hn)]
    obtain ⟨b, hb⟩ := coordinate_pow_dvd_of_taylorCoeff_zero (k i) a hVan
    refine ⟨b, mul_left_cancel₀ (pow_ne_zero (k i) (PowerSeries.X_ne_zero (R := K))) ?_⟩
    calc
      PowerSeries.X ^ k i * taylor r b = taylor r a := by
        rw [hb, map_mul, map_pow, taylor_coordinate]
      _ = _ := hTaylor
  choose entries hEntries using hEntry
  exact ⟨entries, Matrix.ext hEntries⟩

set_option maxHeartbeats 1300000 in
/-- A polynomial unit prepares the finite jets, after which an integral
shear shifts the residue and keeps the Euler coefficient analytic. -/
theorem exists_analyticEulerConnection_shift_residue
    (G : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (k : ι → ℕ) (hM : ∀ i j, k i ≠ k j → M i j = 0)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    ∃ (H : (Matrix ι ι (TateDisk K r))ˣ) (G' : Matrix ι ι (TateDisk K r)) (Z : Matrix ι ι K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      diagonalPowerSeries k * Z = ((taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y) *
        diagonalPowerSeries k ∧
      Z.map powerSeriesEuler = (taylor r).mapMatrix G' * Z -
        Z * (PowerSeries.C K).mapMatrix (M - diagonalExponentShift k) ∧
      diagonalPowerSeries k * (taylor r).mapMatrix G' =
        ((taylor r).mapMatrix (((H : Matrix ι ι (TateDisk K r)).map euler +
          (H : Matrix ι ι (TateDisk K r)) * G) * (↑H⁻¹ : Matrix ι ι (TateDisk K r))) -
            (PowerSeries.C K).mapMatrix (diagonalExponentShift k)) * diagonalPowerSeries k := by
  let N := Finset.univ.sup k
  have hk (i : ι) : k i ≤ N := Finset.le_sup (f := k) (Finset.mem_univ _)
  obtain ⟨U, hU₀, hJets⟩ := exists_polynomialUnit_offDiagonalJet_eq_zero Y hY₀ N
  let T := taylor (K := K) r
  let F : K[X] →+* TateDisk K r := (ofPolynomial (r := r)).toRingHom
  let H := Units.map F.mapMatrix.toMonoidHom U
  let P : Matrix ι ι (TateDisk K r) := H
  let G₀ := (P.map euler + P * G) * (↑H⁻¹ : Matrix ι ι (TateDisk K r))
  let W := T.mapMatrix P * Y
  let C₀ := (PowerSeries.C K).mapMatrix M
  have hTaylorP : T.mapMatrix P = Polynomial.coeToPowerSeries.ringHom.mapMatrix (U : Matrix ι ι K[X]) :=
    Matrix.ext fun i j => taylor_coe r (show GaussPolynomial K r from (U : Matrix ι ι K[X]) i j)
  have hTaylorP₀ : (PowerSeries.constantCoeff K).mapMatrix (T.mapMatrix P) = 1 := by
    rw [hTaylorP, ← hU₀]
    ext i j : 1
    exact (Polynomial.constantCoeff_coe ((U : Matrix ι ι K[X]) i j)).trans
      (Polynomial.coeff_zero_eq_eval_zero ((U : Matrix ι ι K[X]) i j))
  have hW₀ : (PowerSeries.constantCoeff K).mapMatrix W = 1 := by
    change (PowerSeries.constantCoeff K).mapMatrix (T.mapMatrix P * Y) = 1
    rw [map_mul, hTaylorP₀, hY₀, mul_one]
  have hW : W.map powerSeriesEuler = T.mapMatrix G₀ * W - W * C₀ := by
    have hG₀ : G₀ * P = P.map euler + P * G := by
      change ((P.map euler + P * G) * (↑H⁻¹ : Matrix ι ι (TateDisk K r))) * P = _
      rw [mul_assoc, show (↑H⁻¹ : Matrix ι ι (TateDisk K r)) * P = 1 from H.inv_mul, mul_one]
    have hD : T.mapMatrix (P.map euler) = (T.mapMatrix P).map powerSeriesEuler :=
      Matrix.ext fun i j => taylor_euler (P i j)
    have hT : T.mapMatrix G₀ * T.mapMatrix P =
        (T.mapMatrix P).map powerSeriesEuler + T.mapMatrix P * T.mapMatrix G := by
      rw [← map_mul, hG₀, map_add, hD, map_mul]
    change (T.mapMatrix P * Y).map powerSeriesEuler =
      T.mapMatrix G₀ * (T.mapMatrix P * Y) - (T.mapMatrix P * Y) * C₀
    rw [powerSeriesEuler_matrix_mul, hY, ← mul_assoc (T.mapMatrix G₀), hT]
    change (T.mapMatrix P).map powerSeriesEuler * Y + T.mapMatrix P * (T.mapMatrix G * Y - Y * C₀) = _
    noncomm_ring
  obtain ⟨Z, hZ, hZ₀⟩ := exists_normalized_shearedReduction k hk W hW₀ (by
    dsimp only [W]
    rw [hTaylorP]
    exact hJets)
  obtain ⟨D, hD, hCleared⟩ := exists_shearedEulerConnection k M hM (T.mapMatrix G₀) W Z hW hZ hZ₀
  let J := (algebraMap K (TateDisk K r)).mapMatrix (diagonalExponentShift k)
  have hJ : T.mapMatrix J = (PowerSeries.C K).mapMatrix (diagonalExponentShift k) :=
    Matrix.ext fun i j => taylor_algebraMap r (diagonalExponentShift k i j)
  have hC : diagonalPowerSeries k * D = T.mapMatrix (G₀ - J) * diagonalPowerSeries k := by
    rw [map_sub, hJ]
    exact hCleared
  obtain ⟨G', hG'⟩ := exists_analyticMatrix_of_diagonal_clearing k (G₀ - J) D hC
  exact ⟨H, G', Z, hZ₀, hZ, hG' ▸ hD, hG' ▸ hCleared⟩

end EValuesFactorization.TateDisk
