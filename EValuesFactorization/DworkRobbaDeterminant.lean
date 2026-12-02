import EValuesFactorization.DworkRobbaRankOne
import Stage15DeterminantNonvanishing

/-! A normalized convergent solution matrix has a bounded determinant at
its common radius, as used in effective convergence estimates. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

private theorem le_powerSeriesRadius_finset_prod {ι : Type*} (s : Finset ι) (f : ι → L⟦X⟧)
    {R : ℝ≥0∞} (h : ∀ i ∈ s, R ≤ powerSeriesRadius (f i)) :
    R ≤ powerSeriesRadius (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [← map_one (PowerSeries.C L), powerSeriesRadius_C]
    exact le_top
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (le_min (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).trans
      (min_le_powerSeriesRadius_mul _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every common per-entry radius is a radius bound for the determinant. -/
theorem matrixPowerSeriesRadius_le_det (Y : Matrix ι ι L⟦X⟧) :
    matrixPowerSeriesRadius Y ≤ powerSeriesRadius Y.det := by
  rw [Matrix.det_apply']
  apply le_powerSeriesRadius_sum
  intro σ _
  have hSign : powerSeriesRadius ((Equiv.Perm.sign σ : ℤ) : L⟦X⟧) = ⊤ := by
    rw [← map_intCast (PowerSeries.C L) (Equiv.Perm.sign σ : ℤ), powerSeriesRadius_C]
  refine (le_min ?_ (le_powerSeriesRadius_finset_prod _ _ fun i _ =>
    matrixPowerSeriesRadius_le_entry Y (σ i) i)).trans (min_le_powerSeriesRadius_mul _ _)
  rw [hSign]
  exact le_top

omit [IsUltrametricDist L] [DecidableEq ι] in
/-- Every common per-entry radius is a radius bound for the trace. -/
theorem matrixPowerSeriesRadius_le_trace (Y : Matrix ι ι L⟦X⟧) :
    matrixPowerSeriesRadius Y ≤ powerSeriesRadius Y.trace := by
  unfold Matrix.trace
  exact le_powerSeriesRadius_sum _ _ _ (fun i _ => matrixPowerSeriesRadius_le_entry Y i i)

/-- For a normalized fundamental matrix of arbitrary rank the determinant
has coefficients bounded by the inverse powers of the common radius. -/
theorem weighted_determinant_solution_coeff_le_one [CompleteSpace L] [CharZero L]
    (Y A : Matrix ι ι L⟦X⟧) (h0 : (PowerSeries.constantCoeff L).mapMatrix Y = 1)
    (hDerivative : formalMatrixDerivative Y = A * Y)
    {R : ℝ} (hR : 0 < R)
    (hY : ENNReal.ofReal R ≤ matrixPowerSeriesRadius Y)
    (hA : ENNReal.ofReal R ≤ matrixPowerSeriesRadius A) (n : ℕ) :
    ‖PowerSeries.coeff L n Y.det‖ * R ^ n ≤ 1 := by
  have hDet0 : PowerSeries.constantCoeff L Y.det = 1 := by
    rw [RingHom.map_det, h0, Matrix.det_one]
  have hAbel : PowerSeries.derivative L Y.det = A.trace * Y.det := by
    apply StrictEUnit.derivation_det_eq_trace_mul (PowerSeries.derivative L) A Y
    exact hDerivative
  exact weighted_scalar_solution_coeff_le_one Y.det A.trace hDet0 hAbel hR
    (hY.trans (matrixPowerSeriesRadius_le_det Y))
    (hA.trans (matrixPowerSeriesRadius_le_trace A)) n

end EValuesFactorization
