import EValuesFactorization.ChristolFallingCoefficients
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Integer diagonal shifts of a regular-singular reduction with controlled jets. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Diagonal powers used to change the integral part of the exponents. -/
def diagonalPowerSeries (k : ι → ℕ) : Matrix ι ι K⟦X⟧ :=
  Matrix.diagonal fun i => PowerSeries.X ^ k i

/-- Diagonal matrix of the corresponding logarithmic derivatives. -/
def diagonalExponentShift (k : ι → ℕ) : Matrix ι ι K :=
  Matrix.diagonal fun i => (k i : K)

/-- Removing finite off-diagonal jets makes the diagonal shear a
normalized power-series matrix. -/
theorem exists_normalized_shearedReduction (k : ι → ℕ) {N : ℕ} (hk : ∀ i, k i ≤ N)
    (Y : Matrix ι ι K⟦X⟧) (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hJets : ∀ i j, i ≠ j → ∀ n ≤ N, PowerSeries.coeff K n (Y i j) = 0) :
    ∃ Z : Matrix ι ι K⟦X⟧, diagonalPowerSeries k * Z = Y * diagonalPowerSeries k ∧
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 := by
  have hDvd (i j : ι) : (PowerSeries.X : K⟦X⟧) ^ k i ∣ Y i j * PowerSeries.X ^ k j := by
    by_cases hij : i = j
    · subst j
      exact dvd_mul_left _ _
    · apply dvd_mul_of_dvd_left _ _
      exact PowerSeries.X_pow_dvd_iff.mpr (fun n hn => hJets i j hij n (hn.le.trans (hk i)))
  choose entries hZ using hDvd
  let Z : Matrix ι ι K⟦X⟧ := entries
  have hD : diagonalPowerSeries k * Z = Y * diagonalPowerSeries k := by
    ext i j : 1
    simp only [diagonalPowerSeries, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (hZ i j).symm
  refine ⟨Z, hD, ?_⟩
  ext i j : 1
  have h := congrArg (PowerSeries.coeff K (k i)) (hZ i j)
  change PowerSeries.coeff K (k i) (Y i j * PowerSeries.X ^ k j) =
    PowerSeries.coeff K (k i) (PowerSeries.X ^ k i * Z i j) at h
  rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, tsub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mul_X_pow'] at h
  change PowerSeries.constantCoeff K (Z i j) = (1 : Matrix ι ι K) i j
  by_cases hij : i = j
  · subst j
    rw [if_pos le_rfl, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h.symm.trans (congrArg (fun Q : Matrix ι ι K => Q i i) hY₀)
  · rw [Matrix.one_apply_ne hij, ← h]
    split_ifs with hle
    · exact hJets i j hij _ ((Nat.sub_le _ _).trans (hk i))
    · rfl

/-- Euler differentiation of the diagonal coordinate powers gives their
diagonal exponents. -/
theorem euler_diagonalPowerSeries (k : ι → ℕ) :
    (diagonalPowerSeries (K := K) k).map powerSeriesEuler =
      (PowerSeries.C K).mapMatrix (diagonalExponentShift k) * diagonalPowerSeries k := by
  ext i j : 1
  simp only [Matrix.map_apply, diagonalPowerSeries, Matrix.mul_diagonal, RingHom.mapMatrix_apply,
    diagonalExponentShift]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    apply PowerSeries.ext
    intro n
    rw [coeff_powerSeriesEuler, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h
    · subst n; rfl
    · simp
  · simp [Matrix.diagonal_apply_ne _ hij, powerSeriesEuler]

private theorem diagonalPowerSeries_commutes (k : ι → ℕ) (M : Matrix ι ι K)
    (hM : ∀ i j, k i ≠ k j → M i j = 0) :
    diagonalPowerSeries (K := K) k * (PowerSeries.C K).mapMatrix M =
      (PowerSeries.C K).mapMatrix M * diagonalPowerSeries k := by
  ext i j : 1
  simp only [diagonalPowerSeries, Matrix.diagonal_mul, Matrix.mul_diagonal, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  by_cases h : k i = k j
  · rw [h, mul_comm]
  · rw [hM i j h, map_zero, mul_zero, zero_mul]

/-- The origin shearing relation yields a formal regular-singular matrix
with shifted residue and a cleared identity for its Euler coefficient. -/
theorem exists_shearedEulerConnection (k : ι → ℕ) (M : Matrix ι ι K)
    (hM : ∀ i j, k i ≠ k j → M i j = 0)
    (G Y Z : Matrix ι ι K⟦X⟧)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hD : diagonalPowerSeries k * Z = Y * diagonalPowerSeries k)
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1) :
    ∃ G' : Matrix ι ι K⟦X⟧,
      Z.map powerSeriesEuler = G' * Z - Z * (PowerSeries.C K).mapMatrix (M - diagonalExponentShift k) ∧
      diagonalPowerSeries k * G' =
        (G - (PowerSeries.C K).mapMatrix (diagonalExponentShift k)) * diagonalPowerSeries k := by
  let D := diagonalPowerSeries (K := K) k
  let A := (PowerSeries.C K).mapMatrix M
  let J := (PowerSeries.C K).mapMatrix (diagonalExponentShift k)
  let E' := Z.map powerSeriesEuler + Z * (A - J)
  have hZu : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hZ₀, Matrix.det_one]; exact isUnit_one))
  obtain ⟨u, hu⟩ := hZu
  let G' := E' * (↑u⁻¹ : Matrix ι ι K⟦X⟧)
  have hG' : G' * Z = E' := by
    change (E' * (↑u⁻¹ : Matrix ι ι K⟦X⟧)) * Z = E'
    rw [mul_assoc, ← hu, u.inv_mul, mul_one]
  have hA : D * A = A * D := diagonalPowerSeries_commutes k M hM
  have hJ : D * J = J * D := diagonalPowerSeries_commutes k _ fun i j h =>
    Matrix.diagonal_apply_ne _ (fun hij => h (congrArg k hij))
  have hDY : D * (Z.map powerSeriesEuler) =
      (Y.map powerSeriesEuler) * D + Y * (J * D) - (J * D) * Z := by
    have h := congrArg (fun Q : Matrix ι ι K⟦X⟧ => Q.map powerSeriesEuler) hD
    change (D * Z).map powerSeriesEuler = (Y * D).map powerSeriesEuler at h
    have hDE : D.map powerSeriesEuler = J * D := euler_diagonalPowerSeries k
    simp only [powerSeriesEuler_matrix_mul, hDE] at h
    exact eq_sub_of_add_eq' h
  refine ⟨G', ?_, ?_⟩
  · rw [hG', map_sub]
    change Z.map powerSeriesEuler = Z.map powerSeriesEuler + Z * (A - J) - Z * (A - J)
    rw [add_sub_cancel_right]
  · have hUnit : IsUnit Z := hu ▸ u.isUnit
    apply hUnit.mul_left_inj.mp
    change (D * G') * Z = ((G - J) * D) * Z
    rw [mul_assoc D, hG', show E' = Z.map powerSeriesEuler + Z * (A - J) from rfl, mul_add, hDY,
      ← mul_assoc D Z, hD, hY, mul_assoc (G - J), hD]
    rw [mul_assoc Y D, mul_sub D, hA, hJ]
    change (G * Y - Y * A) * D + Y * (J * D) - (J * D) * Z + Y * (A * D - J * D) =
      (G - J) * (Y * D)
    rw [mul_assoc J D, show D * Z = Y * D from hD]
    noncomm_ring

end EValuesFactorization
