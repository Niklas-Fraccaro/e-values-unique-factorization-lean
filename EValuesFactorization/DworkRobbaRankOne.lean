import EValuesFactorization.GenericRationalGauge
import EValuesFactorization.NumberFieldBombieriGalochkin
import EValuesFactorization.TateDiskEulerUnit

/-! The effective local coefficient estimate in rank one. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

section Scalar

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharZero L]

omit [CharZero L] in
private theorem TateDisk.norm_eq_one_of_isUnit_of_evalAtZero_eq_one {s : ℝ≥0} [Fact (0 < s)]
    {a : TateDisk L s} (ha : IsUnit a) (h0 : TateDisk.evalAtZero s a = 1) : ‖a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hNorm (b : TateDisk L s) : ‖TateDisk.evalAtZero s b‖ ≤ ‖b‖ := by
    simpa only [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      TateDisk.constantCoeff_taylor] using TateDisk.weighted_taylor_coeff_le s b 0
  have hInvZero : TateDisk.evalAtZero s (↑u⁻¹ : TateDisk L s) = 1 := by
    have h := (TateDisk.evalAtZero s).congr_arg u.mul_inv
    rwa [map_mul, h0, one_mul, map_one] at h
  have hA := hNorm (u : TateDisk L s)
  have hB := hNorm (↑u⁻¹ : TateDisk L s)
  rw [h0, norm_one] at hA
  rw [hInvZero, norm_one] at hB
  have hProd : ‖(u : TateDisk L s)‖ * ‖(↑u⁻¹ : TateDisk L s)‖ = 1 := by
    rw [← TateDisk.norm_mul, u.mul_inv, norm_one]
  exact le_antisymm ((le_mul_of_one_le_right (norm_nonneg _) hB).trans_eq hProd) hA

/-- Every closed disk strictly inside the radii of a scalar solution and its
connection coefficient bounds the weighted coefficients of the normalized solution by one. -/
theorem weighted_scalar_solution_coeff_le_one_of_lt_radius
    (y a : L⟦X⟧) (h0 : PowerSeries.constantCoeff L y = 1)
    (hDerivative : PowerSeries.derivative L y = a * y)
    {s : ℝ≥0} (hs : 0 < s)
    (hY : (s : ℝ≥0∞) < powerSeriesRadius y) (hA : (s : ℝ≥0∞) < powerSeriesRadius a) (n : ℕ) :
    ‖PowerSeries.coeff L n y‖ * (s : ℝ) ^ n ≤ 1 := by
  letI : Fact (0 < s) := ⟨hs⟩
  obtain ⟨f, hf⟩ := TateDisk.exists_taylor_eq_of_lt_powerSeriesRadius y hY
  obtain ⟨g, hg⟩ := TateDisk.exists_taylor_eq_of_lt_powerSeriesRadius a hA
  have hf0 : TateDisk.evalAtZero s f = 1 := by
    rw [← TateDisk.constantCoeff_taylor, hf, h0]
  have hDeriv : TateDisk.derivative f = g * f := by
    apply TateDisk.taylor_injective s
    rw [TateDisk.taylor_derivative, hf, map_mul, hg, hf, hDerivative]
  have hEuler : TateDisk.euler f = (TateDisk.coordinate s * g) * f := by
    change TateDisk.coordinate s * TateDisk.derivative f = _
    rw [hDeriv, mul_assoc]
  have hUnit := TateDisk.isUnit_of_euler_eq_mul (hf0.trans_ne one_ne_zero) _ hEuler
  have hNorm := TateDisk.weighted_taylor_coeff_le s f n
  rwa [hf, TateDisk.norm_eq_one_of_isUnit_of_evalAtZero_eq_one hUnit hf0] at hNorm

/-- The scalar estimate remains valid at the smaller of the two radii by continuity. -/
theorem weighted_scalar_solution_coeff_le_one
    (y a : L⟦X⟧) (h0 : PowerSeries.constantCoeff L y = 1)
    (hDerivative : PowerSeries.derivative L y = a * y)
    {R : ℝ} (hR : 0 < R)
    (hY : ENNReal.ofReal R ≤ powerSeriesRadius y) (hA : ENNReal.ofReal R ≤ powerSeriesRadius a)
    (n : ℕ) :
    ‖PowerSeries.coeff L n y‖ * R ^ n ≤ 1 := by
  let B : Set ℝ := {x | ‖PowerSeries.coeff L n y‖ * x ^ n ≤ 1}
  have hClosed : IsClosed B := isClosed_le (continuous_const.mul (continuous_id.pow n)) continuous_const
  have hOpen : Set.Ioo 0 R ⊆ B := by
    intro x hx
    have hxPos : 0 < x := hx.1
    have hlt : ENNReal.ofReal x < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr hx.2
    have hs : 0 < x.toNNReal := Real.toNNReal_pos.mpr hxPos
    have h := weighted_scalar_solution_coeff_le_one_of_lt_radius y a h0 hDerivative hs
      (hlt.trans_le hY) (hlt.trans_le hA) n
    simpa only [B, Set.mem_setOf_eq, Real.coe_toNNReal _ hxPos.le] using h
  have hMem : R ∈ closure (Set.Ioo 0 R) := by
    rw [closure_Ioo (ne_of_lt hR)]
    exact ⟨hR.le, le_rfl⟩
  exact (hClosed.closure_subset_iff.mpr hOpen) hMem

end Scalar

section Generic

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

/-- The actual generic fundamental matrix satisfies the rank-one
Dwork--Robba bound, which has no prime-power correction. -/
theorem norm_gaussPointFundamentalCoeff_le_rankOne (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin 1) (Fin 1) K[X])
    (n : ℕ) (i j : Fin 1) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
      1 / (gaussPointMatrixCappedRadius T U 0).toReal ^ n := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  let hρ : (0 : ℝ≥0) < 1 := zero_lt_one
  let L := CompletedGaussField K hρ
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let Y := gaussPointFundamentalMatrix hρ T U
  let y := Y 0 0
  let M := algebraMap K[X] (RatFunc K)
  let A (i j : Fin 1) := M (U i j) / M T
  let τ := rationalTaylorAt hρ (CompletedGaussField.isGaussPoint (K := K) hρ)
  let a := τ (A 0 0)
  have hTnz : M T ≠ 0 := by
    simpa only [M, map_zero] using (RatFunc.algebraMap_injective K).ne hT
  have hClear (i j : Fin 1) : M (U i j) = M T * A i j := by
    change _ = _ * (_ / _)
    rw [mul_comm, div_mul_cancel₀ _ hTnz]
  have hDeriv : PowerSeries.derivative L y = a * y := by
    have h := congrArg (fun Q : Matrix (Fin 1) (Fin 1) L⟦X⟧ => Q 0 0)
      (gaussPointFundamentalMatrix_derivative_eq_rationalTaylor hρ A T hT U hClear)
    simpa only [formalMatrixDerivative, Matrix.map_apply, Matrix.mul_apply, RingHom.mapMatrix_apply,
      Fin.sum_univ_one, a, τ, y, Y] using h
  have hConstMat : (PowerSeries.constantCoeff L).mapMatrix Y = 1 := formalFundamentalMatrix_constantCoeff _
  have h0 : PowerSeries.constantCoeff L y = 1 := by
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply_eq, y] using
      congrArg (fun Q : Matrix (Fin 1) (Fin 1) L => Q 0 0) hConstMat
  let R := gaussPointMatrixCappedRadius T U 0
  have hR : 0 < R.toReal := gaussPointMatrixCappedRadius_toReal_pos_padic p T hT U 0
  have hROne : R ≤ 1 := by
    unfold R gaussPointMatrixCappedRadius
    exact (min_le_left _ _).trans_eq (by simp)
  have hRFin : R ≠ ⊤ := (hROne.trans_lt ENNReal.one_lt_top).ne
  have hRy : R ≤ powerSeriesRadius y := by
    let hρ₀ := Real.toNNReal_pos.mpr (Real.exp_pos (0 : ℝ))
    let Y₀ := gaussPointFundamentalMatrix hρ₀ T U
    have hRMat : R ≤ matrixPowerSeriesRadius Y₀ := min_le_right _ _
    have hEntry := hRMat.trans (matrixPowerSeriesRadius_le_entry Y₀ 0 0)
    have hPoint {a b : ℝ≥0} (hab : a = b) (ha : 0 < a) (hb : 0 < b) :
        powerSeriesRadius (gaussPointFundamentalMatrix ha T U 0 0) =
          powerSeriesRadius (gaussPointFundamentalMatrix hb T U 0 0) := by
      subst b
      rfl
    exact hEntry.trans_eq (hPoint (by simp : (Real.exp 0).toNNReal = 1) hρ₀ hρ)
  have hRa : R ≤ powerSeriesRadius a := hROne.trans
    (by simpa only [ENNReal.coe_one] using
      le_powerSeriesRadius_rationalTaylorAt hρ (CompletedGaussField.isGaussPoint hρ) (A 0 0))
  rw [le_div_iff₀ (pow_pos hR n)]
  exact weighted_scalar_solution_coeff_le_one y a h0 hDeriv hR
    ((ENNReal.ofReal_toReal hRFin).trans_le hRy) ((ENNReal.ofReal_toReal hRFin).trans_le hRa) n

end Generic

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- In rank one the local analytic hypothesis of the number-field
denominator transfer holds at every place. -/
theorem numberFieldDworkRobbaCoefficientBound_rankOne (T : K[X]) (hT : T ≠ 0)
    (U : Matrix (Fin 1) (Fin 1) K[X]) (v : NumberField.FinitePlace K) :
    numberFieldDworkRobbaCoefficientBound T U v := by
  intro n i j
  simpa [numberFieldConnectionGenericRadius] using norm_gaussPointFundamentalCoeff_le_rankOne
    (finitePlaceRationalPrime v) (finitePlacePolynomial v T) (Polynomial.map_ne_zero hT)
    (finitePlacePolynomialMatrix v U) n i j

end NumberField

end EValuesFactorization
