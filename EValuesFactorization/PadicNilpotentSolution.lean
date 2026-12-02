import EValuesFactorization.GenericFundamentalRadius
import EValuesFactorization.PadicTranslatedLog

/-! The normalized translated solution for the nilpotent part of a residue. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K]

/-- The derivative of a scalar series times a power series matrix. -/
theorem formalMatrixDerivative_smul (f : K⟦X⟧) (A : Matrix ι ι K⟦X⟧) :
    formalMatrixDerivative (f • A) =
      PowerSeries.derivative K f • A + f • formalMatrixDerivative A := by
  apply Matrix.ext
  intro i j
  simp only [formalMatrixDerivative, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Derivation.leibniz]
  ring

variable [Fintype ι] [DecidableEq ι]

private def translatedNilpotentTerm (t : K) (N : Matrix ι ι K) (n : ℕ) :
    Matrix ι ι K⟦X⟧ :=
  (PowerSeries.C K ((n.factorial : K)⁻¹) * translatedPowerSeriesLog t ^ n) •
    (PowerSeries.C K).mapMatrix (N ^ n)

/-- The truncated exponential of the residue matrix times the translated logarithm. -/
def translatedNilpotentSolution (t : K) (N : Matrix ι ι K) (d : ℕ) :
    Matrix ι ι K⟦X⟧ :=
  ∑ n ∈ Finset.range (d + 1), translatedNilpotentTerm t N n

private theorem translatedNilpotentTerm_zero (t : K) (N : Matrix ι ι K) :
    translatedNilpotentTerm t N 0 = 1 := by
  simp [translatedNilpotentTerm]

@[simp] theorem constantCoeff_translatedNilpotentSolution (t : K)
    (N : Matrix ι ι K) (d : ℕ) :
    (PowerSeries.constantCoeff K).mapMatrix (translatedNilpotentSolution t N d) = 1 := by
  rw [translatedNilpotentSolution, map_sum, Finset.sum_eq_single 0]
  · rw [translatedNilpotentTerm_zero, map_one]
  · intro n _ hn
    apply Matrix.ext
    intro i j
    simp [translatedNilpotentTerm, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, hn]
  · simp

private theorem derivative_translatedNilpotentTerm_succ [CharZero K] {t : K} (ht : t ≠ 0)
    (N : Matrix ι ι K) (n : ℕ) :
    (PowerSeries.C K t + PowerSeries.X) •
      formalMatrixDerivative (translatedNilpotentTerm t N (n + 1)) =
      (PowerSeries.C K).mapMatrix N * translatedNilpotentTerm t N n := by
  have hConst : formalMatrixDerivative ((PowerSeries.C K).mapMatrix (N ^ (n + 1))) = 0 := by
    apply Matrix.ext
    intro i j
    simp [formalMatrixDerivative, RingHom.mapMatrix_apply, Matrix.map_apply]
  let ℓ := translatedPowerSeriesLog t
  let q := PowerSeries.C K t + PowerSeries.X
  let c := PowerSeries.C K
  let z (m : ℕ) := c ((m.factorial : K)⁻¹) * ℓ ^ m
  have hc : ((n + 1).factorial : K)⁻¹ * ((n + 1 : ℕ) : K) = (n.factorial : K)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), mul_one]
  have hg (m : ℕ) : z m = c ((m.factorial : K)⁻¹) * ℓ ^ m := rfl
  have hEuler : q * PowerSeries.derivative K (z (n + 1)) = z n := by
    have hLog : q * PowerSeries.derivative K ℓ = 1 := translatedPowerSeriesLog_equation ht
    rw [hg, hg, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [c, PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero, nsmul_eq_mul,
      Nat.add_sub_cancel]
    calc
      _ = (q * PowerSeries.derivative K ℓ) *
          (c (((n + 1).factorial : K)⁻¹) * c ((n + 1 : ℕ) : K) * ℓ ^ n) := by
        rw [map_natCast]
        ring
      _ = _ := by rw [hLog, one_mul, ← map_mul, hc]
  change q • formalMatrixDerivative (z (n + 1) • c.mapMatrix (N ^ (n + 1))) =
    c.mapMatrix N * (z n • c.mapMatrix (N ^ n))
  rw [formalMatrixDerivative_smul, hConst, smul_zero, add_zero, smul_smul, hEuler,
    Matrix.mul_smul, ← map_mul, ← pow_succ']

/-- The finite exponential solves the translated regular-singular equation
when the truncation index is at least the nilpotence index. -/
theorem translatedNilpotentSolution_equation [CharZero K] {t : K} (ht : t ≠ 0)
    {N : Matrix ι ι K} {d : ℕ}
    (hN : N ^ (d + 1) = 0) :
    (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative (translatedNilpotentSolution t N d) =
      (PowerSeries.C K).mapMatrix N * translatedNilpotentSolution t N d := by
  let q := PowerSeries.C K t + PowerSeries.X
  let F := translatedNilpotentTerm t N
  let B := (PowerSeries.C K).mapMatrix N
  let D := matrixDerivative (PowerSeries.derivative K) (n := ι)
  have hD₀ : D (F 0) = 0 := by
    rw [show F 0 = 1 from translatedNilpotentTerm_zero t N, matrixDerivative_one]
  have hEnd : B * F d = 0 := by
    change (PowerSeries.C K).mapMatrix N *
        ((PowerSeries.C K ((d.factorial : K)⁻¹) * translatedPowerSeriesLog t ^ d) •
          (PowerSeries.C K).mapMatrix (N ^ d)) = 0
    rw [Matrix.mul_smul, ← map_mul, ← pow_succ', hN, map_zero, smul_zero]
  change q • D (∑ n ∈ Finset.range (d + 1), F n) =
    B * ∑ n ∈ Finset.range (d + 1), F n
  calc
    _ = ∑ n ∈ Finset.range d, q • D (F (n + 1)) := by
      rw [Finset.sum_range_succ', map_add, hD₀, add_zero, map_sum, Finset.smul_sum]
    _ = ∑ n ∈ Finset.range d, B * F n :=
      Finset.sum_congr rfl fun n _ => derivative_translatedNilpotentTerm_succ ht N n
    _ = _ := by rw [Finset.sum_range_succ, mul_add, hEnd, add_zero, Finset.mul_sum]

section Radius

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

/-- The nilpotent solution converges up to the norm of the translation center. -/
theorem le_matrixPowerSeriesRadius_translatedNilpotentSolution
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] {t : L} (ht : t ≠ 0)
    (N : Matrix ι ι L) (d : ℕ) :
    (‖t‖₊ : ℝ≥0∞) ≤ matrixPowerSeriesRadius (translatedNilpotentSolution t N d) := by
  have hc (a : L) : (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (PowerSeries.C L a) := by
    rw [powerSeriesRadius_C]
    exact le_top
  let ℓ := translatedPowerSeriesLog t
  have hp (n : ℕ) : (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (ℓ ^ n) := by
    induction n with
    | zero => rw [pow_zero, ← map_one (PowerSeries.C L)]; exact hc 1
    | succ n ih =>
      rw [pow_succ]
      exact (le_min ih (le_powerSeriesRadius_translatedPowerSeriesLog p ht)).trans
        (min_le_powerSeriesRadius_mul _ _)
  refine le_iInf fun i => le_iInf fun j => ?_
  rw [translatedNilpotentSolution, Matrix.sum_apply]
  apply le_powerSeriesRadius_sum
  intro n _
  change (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius
    ((PowerSeries.C L ((n.factorial : L)⁻¹) * ℓ ^ n) * PowerSeries.C L ((N ^ n) i j))
  exact (le_min ((le_min (hc _) (hp n)).trans (min_le_powerSeriesRadius_mul _ _))
    (hc _)).trans (min_le_powerSeriesRadius_mul _ _)

end Radius
end EValuesFactorization
