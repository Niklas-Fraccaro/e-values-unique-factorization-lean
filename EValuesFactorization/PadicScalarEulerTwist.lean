import EValuesFactorization.LocalEulerFundamentalMatrix
import EValuesFactorization.PadicMonomialSolution
import EValuesFactorization.PadicNilpotentSolution
import Mathlib.NumberTheory.Padics.RingHoms

/-! Scalar p-integral residue shifts preserve the capped generic radius. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] {d : ℕ}

/-- Every p-adic integer has a single digit whose subtraction puts it in
the small residue disk. -/
theorem exists_padicInt_digit_sub_norm_le (a : ℤ_[p]) :
    ∃ k : ℕ, k < p ∧ ‖a - (k : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  refine ⟨a.zmodRepr, PadicInt.zmodRepr_lt_p a, ?_⟩
  have h := PadicInt.sub_zmodRepr_mem a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  rw [hb, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) (PadicInt.norm_le_one b)

omit [IsUltrametricDist K] [CharZero K] [IsBoundedSMul ℤ_[p] K] in
/-- Opposite p-integral exponents give mutually inverse translated monomials. -/
theorem padicMonomialSolution_mul_neg (a : ℤ_[p]) (t : K) :
    padicMonomialSolution a t * padicMonomialSolution (-a) t = 1 := by
  have hZero : PowerSeries.binomialSeries K (0 : ℤ_[p]) = 1 := by
    ext n
    cases n with
    | zero => simp [PowerSeries.binomialSeries_coeff]
    | succ n => simp [PowerSeries.binomialSeries_coeff, Ring.choose_zero_succ]
  rw [padicMonomialSolution, padicMonomialSolution, ← map_mul, ← PowerSeries.binomialSeries_add,
    add_neg_cancel, hZero, map_one]

private theorem capped_radius_eq_of_monomial_smul (a : ℤ_[p]) {t : K} (ht : t ≠ 0)
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) :
    min (‖t‖₊ : ℝ≥0∞) (matrixPowerSeriesRadius (padicMonomialSolution a t • Y)) =
      min (‖t‖₊ : ℝ≥0∞) (matrixPowerSeriesRadius Y) := by
  have h (b : ℤ_[p]) (V : Matrix (Fin d) (Fin d) K⟦X⟧) :
      min (‖t‖₊ : ℝ≥0∞) (matrixPowerSeriesRadius V) ≤
        min (‖t‖₊ : ℝ≥0∞) (matrixPowerSeriesRadius (padicMonomialSolution b t • V)) := by
    refine le_min (min_le_left _ _) (le_iInf fun i => le_iInf fun j => ?_)
    apply le_trans _ (min_le_powerSeriesRadius_mul (padicMonomialSolution b t) (V i j))
    exact le_min ((min_le_left _ _).trans (le_powerSeriesRadius_padicMonomialSolution b ht))
      ((min_le_right _ _).trans (matrixPowerSeriesRadius_le_entry _ _ _))
  apply le_antisymm _ (h a Y)
  have hBack := h (-a) (padicMonomialSolution a t • Y)
  rw [smul_smul, mul_comm, padicMonomialSolution_mul_neg, one_smul] at hBack
  exact hBack

/-- Adding a p-integral scalar to the Euler matrix multiplies the normalized
fundamental matrix by the translated monomial. -/
theorem localEulerFundamentalMatrix_padicScalarShift (a : ℤ_[p]) {t : K} (ht : t ≠ 0)
    (G : Matrix (Fin d) (Fin d) K⟦X⟧) :
    localEulerFundamentalMatrix t (G + PowerSeries.C K (algebraMap ℤ_[p] K a) • 1) =
      padicMonomialSolution a t • localEulerFundamentalMatrix t G := by
  let x := PowerSeries.C K t + PowerSeries.X
  let y := padicMonomialSolution a t
  let c := PowerSeries.C K (algebraMap ℤ_[p] K a)
  let Y := localEulerFundamentalMatrix t G
  let Z := y • Y
  have hY : x • formalMatrixDerivative Y = G * Y := localEulerFundamentalMatrix_equation ht G
  have hy : x * PowerSeries.derivative K y = c * y := padicMonomialSolution_equation a ht
  have hZ : x • formalMatrixDerivative Z = (G + c • 1) * Z := by
    change x • formalMatrixDerivative (y • Y) = (G + c • 1) * (y • Y)
    rw [formalMatrixDerivative_smul, smul_add, smul_smul, hy, smul_comm x y, hY,
      add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_smul, add_comm]
  have hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1 := by
    rw [← localEulerFundamentalMatrix_constantCoeff t G]
    ext i j : 1
    change PowerSeries.constantCoeff K (y * Y i j) = PowerSeries.constantCoeff K (Y i j)
    rw [map_mul, constantCoeff_padicMonomialSolution, one_mul]
  have h := eq_localEulerFundamentalMatrix_mul_constantCoeff ht _ Z hZ
  rw [hZ₀, map_one, mul_one] at h
  exact h.symm

/-- A p-integral scalar twist leaves the generic radius capped at the
Gauss radius unchanged. -/
theorem capped_localEulerRadius_padicScalarShift (a : ℤ_[p]) {t : K} (ht : t ≠ 0)
    (G : Matrix (Fin d) (Fin d) K⟦X⟧) :
    min (‖t‖₊ : ℝ≥0∞)
        (matrixPowerSeriesRadius (localEulerFundamentalMatrix t
          (G + PowerSeries.C K (algebraMap ℤ_[p] K a) • 1))) =
      min (‖t‖₊ : ℝ≥0∞) (matrixPowerSeriesRadius (localEulerFundamentalMatrix t G)) := by
  rw [localEulerFundamentalMatrix_padicScalarShift a ht]
  exact capped_radius_eq_of_monomial_smul a ht _

end EValuesFactorization
