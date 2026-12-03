import EValuesFactorization.AnalyticOrdinaryGaussPoint
import EValuesFactorization.TateDiskSubstitution
import EValuesFactorization.LogTateGaussNorm
import EValuesFactorization.GenericRationalGauge
import EValuesFactorization.AnalyticEulerGaugeDescent

/-! Generic radii under rational coordinate substitutions with integral local coefficients. -/

noncomputable section

open StrictEUnit Polynomial EValuesFactorization.TateDisk
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

private abbrev unitPos : (0 : ℝ≥0) < 1 := zero_lt_one
abbrev UnitGaussTarget (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  CompletedGaussField K unitPos

/-- The unit Gauss Taylor expansion used by the normalized generic matrix. -/
def unitGaussRationalTaylor : RatFunc K →+* (UnitGaussTarget K)⟦X⟧ :=
  rationalTaylorAt unitPos (CompletedGaussField.isGaussPoint (K := K) unitPos)

private theorem exists_centered_substitution_of_bounded_coefficients
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {r : ℝ≥0} [Fact (0 < r)] (hr : r < 1)
    (f : E⟦X⟧) (hf : ∀ n, ‖PowerSeries.coeff E n f‖ ≤ 1) :
    ∃ a : TateDisk E r, ‖a‖ ≤ r ∧ evalAtZero r a = 0 ∧
      taylor r a = f - PowerSeries.C E (PowerSeries.constantCoeff E f) := by
  let g := f - PowerSeries.C E (PowerSeries.constantCoeff E f)
  have hg (n : ℕ) : ‖PowerSeries.coeff E n g‖ ≤ 1 := by
    change ‖PowerSeries.coeff E n (f - PowerSeries.C E (PowerSeries.constantCoeff E f))‖ ≤ _
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ n => simpa only [map_sub, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, sub_zero] using hf (n+1)
  have hGr : 1 ≤ powerSeriesRadius g := by
    let F := FormalMultilinearSeries.ofScalars E (fun n => PowerSeries.coeff E n g)
    change (↑(1 : ℝ≥0) : ℝ≥0∞) ≤ F.radius
    apply F.le_radius_of_bound 1
    intro n
    simpa only [F, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one] using hg n
  obtain ⟨a, ha⟩ := exists_taylor_eq_of_lt_powerSeriesRadius g
    ((by exact_mod_cast hr : (r : ℝ≥0∞) < 1).trans_le hGr)
  have ha₀ : evalAtZero r a = 0 := by rw [← constantCoeff_taylor, ha]; simp [g]
  refine ⟨a, ?_, ha₀, ha⟩
  by_cases h : a = 0
  · rw [h, norm_zero]
    exact NNReal.coe_nonneg _
  obtain ⟨n, hn⟩ := exists_weighted_taylor_coeff_eq_norm a h
  cases n with
  | zero =>
    rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylor, ha₀, norm_zero] at hn
    exact (h (norm_eq_zero.mp hn.symm)).elim
  | succ n =>
    rw [ha] at hn
    calc
      ‖a‖ = ‖PowerSeries.coeff E (n + 1) g‖ * (r : ℝ) ^ (n + 1) := hn.symm
      _ ≤ (r : ℝ) ^ (n + 1) := mul_le_of_le_one_left (by positivity) (hg _)
      _ ≤ r := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (NNReal.coe_nonneg r)
          (pow_le_one₀ (NNReal.coe_nonneg r) (by exact_mod_cast hr.le))

set_option maxHeartbeats 2400000 in
/-- On every inner unit-scale disk of the original generic solution, the
pulled-back rational system has a normalized analytic solution. -/
theorem le_generic_fundamental_radius_of_rationalPullback
    (σ : RatFunc K →ₐ[K] RatFunc K)
    (hGauss : IsGaussPoint (K := K) 1
      (PowerSeries.constantCoeff (UnitGaussTarget K) (unitGaussRationalTaylor (σ RatFunc.X))))
    (hIntegral : ∀ n,
      ‖PowerSeries.coeff (UnitGaussTarget K) n (unitGaussRationalTaylor (σ RatFunc.X))‖ ≤ 1)
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hChange : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) * σ (algebraMap K[X] (RatFunc K) T) =
      algebraMap K[X] (RatFunc K) S * stage14_rationalOrdinaryDerivation (σ RatFunc.X) *
        σ (algebraMap K[X] (RatFunc K) (U i j)))
    {r : ℝ≥0} (hr : 0 < r) (hr₁ : r < 1)
    (hR : (r : ℝ≥0∞) < matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos T U)) :
    (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos S V) := by
  let E := UnitGaussTarget K
  letI : Fact (0 < r) := ⟨hr⟩
  let τ := unitGaussRationalTaylor (K := K)
  let e := algebraMap K[X] (RatFunc K)
  let b := σ RatFunc.X
  let c := PowerSeries.constantCoeff E (τ b)
  obtain ⟨a, ha, ha₀, haT⟩ := exists_centered_substitution_of_bounded_coefficients hr₁ (τ b) hIntegral
  obtain ⟨Y, hY₀, hY⟩ := exists_analytic_ordinaryPointFundamental_at_isGaussPoint hGauss T hT U hR
  let ξ := analyticPolynomialAt (K := K) (r := r) c
  let Φ := substitute a ha
  let π := (taylor (K := E) r).comp Φ
  let Y' := π.mapMatrix Y
  have hSubC (u : E) : Φ (algebraMap E (TateDisk E r) u) = algebraMap E (TateDisk E r) u := by
    change substitute a ha ((show GaussPolynomial E r from Polynomial.C u) : TateDisk E r) = _
    rw [substitute_coe, Polynomial.aeval_C]
  have hSubX : Φ (coordinate r) = a := by
    change substitute a ha ((show GaussPolynomial E r from Polynomial.X) : TateDisk E r) = a
    rw [substitute_coe, Polynomial.aeval_X]
  have hMap : π.comp ξ = (τ.comp σ.toRingHom).comp e := by
    apply Polynomial.ringHom_ext
    · intro u
      have hC : ξ (Polynomial.C u) = algebraMap E (TateDisk E r) (algebraMap K E u) := by
        change Polynomial.aeval _ ((Polynomial.C u).map (algebraMap K E)) = _
        rw [Polynomial.map_C, Polynomial.aeval_C]
      have hσ : σ (e (Polynomial.C u)) = e (Polynomial.C u) := by
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, σ.commutes]
      change taylor r (Φ (ξ (Polynomial.C u))) = τ (σ (e (Polynomial.C u)))
      rw [hC, hSubC, taylor_algebraMap, hσ]
      change PowerSeries.C E (algebraMap K E u) =
        rationalTaylorAt unitPos (CompletedGaussField.isGaussPoint (K := K) unitPos) (e (Polynomial.C u))
      rw [rationalTaylorAt_algebraMap]
      change PowerSeries.C E (algebraMap K E u) = ↑(Polynomial.taylor _ ((Polynomial.C u).map (algebraMap K E)))
      rw [Polynomial.map_C, Polynomial.taylor_C, Polynomial.coe_C]
    · change taylor r (Φ (ξ X)) = τ (σ (e X))
      have hX : ξ (X : K[X]) = algebraMap E (TateDisk E r) c + coordinate r := by
        change Polynomial.aeval _ ((Polynomial.X : K[X]).map (algebraMap K E)) = _
        rw [Polynomial.map_X, Polynomial.aeval_X]
      rw [hX, map_add, hSubC, hSubX, map_add, taylor_algebraMap, haT, RatFunc.algebraMap_X]
      change PowerSeries.C E c + (τ b - PowerSeries.C E c) = τ b
      abel
  have hMap' (P : K[X]) : π (ξ P) = τ (σ (e P)) := RingHom.congr_fun hMap P
  have hD (g : TateDisk E r) :
      PowerSeries.derivative E (π g) = π (derivative g) * τ (stage14_rationalOrdinaryDerivation b) := by
    change PowerSeries.derivative E (taylor r (Φ g)) =
      taylor r (Φ (derivative g)) * τ (stage14_rationalOrdinaryDerivation b)
    rw [← taylor_derivative, derivative_substitute, map_mul, taylor_derivative, haT]
    change _ = taylor r (Φ (derivative g)) * _
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
    congr 1
    exact derivative_rationalTaylorAt unitPos (CompletedGaussField.isGaussPoint (K := K) unitPos) b
  have hY'₀ : (PowerSeries.constantCoeff E).mapMatrix Y' = 1 := by
    rw [← hY₀]
    ext i j : 1
    change PowerSeries.constantCoeff E (taylor r (Φ (Y i j))) = evalAtZero r (Y i j)
    rw [constantCoeff_taylor, evalAtZero_substitute a ha ha₀]
  have hY'Unit : IsUnit Y' := (Matrix.isUnit_iff_isUnit_det _).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hY'₀, Matrix.det_one]; exact isUnit_one))
  have hLocal (i j : Fin d) : τ (σ (e T)) * PowerSeries.derivative E (Y' i j) =
      ∑ k, (τ (stage14_rationalOrdinaryDerivation b) * τ (σ (e (U i k)))) * Y' k j := by
    have h := congrArg (fun Q : Matrix (Fin d) (Fin d) (TateDisk E r) => π (Q i j)) hY
    change π (ξ T * derivative (Y i j)) = π ((ξ.mapMatrix U * Y) i j) at h
    simp only [map_mul, Matrix.mul_apply, RingHom.mapMatrix_apply, map_sum, hMap'] at h
    change τ (σ (e T)) * PowerSeries.derivative E (π (Y i j)) = _
    rw [hD, ← mul_assoc, h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change π (ξ (U i k)) * π (Y k j) * τ (stage14_rationalOrdinaryDerivation b) =
      (τ (stage14_rationalOrdinaryDerivation b) * τ (σ (e (U i k)))) * π (Y k j)
    rw [hMap']
    ac_rfl
  have hT' : e T ≠ 0 := by
    change algebraMap K[X] (RatFunc K) T ≠ 0
    simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne hT
  have hτUnit : IsUnit (τ (σ (e T))) := ((isUnit_iff_ne_zero.mpr hT').map σ.toRingHom).map τ
  have hEq : polynomialTaylorAt (CompletedGaussField.point (K := K) unitPos) S •
      formalMatrixDerivative Y' =
      (polynomialTaylorAt (CompletedGaussField.point (K := K) unitPos)).mapMatrix V * Y' := by
    ext i j : 1
    change polynomialTaylorAt _ S * PowerSeries.derivative E (Y' i j) =
      ∑ k, polynomialTaylorAt _ (V i k) * Y' k j
    simp only [← rationalTaylorAt_algebraMap unitPos (CompletedGaussField.isGaussPoint (K := K) unitPos)]
    change τ (e S) * PowerSeries.derivative E (Y' i j) = ∑ k, τ (e (V i k)) * Y' k j
    apply hτUnit.mul_left_cancel
    rw [mul_left_comm (τ (σ (e T))) (τ (e S)), hLocal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg τ (hChange i k)
    change τ (e (V i k) * σ (e T)) =
      τ (e S * stage14_rationalOrdinaryDerivation b * σ (e (U i k))) at h
    rw [map_mul, map_mul, map_mul] at h
    calc
      _ = (τ (e S) * τ (stage14_rationalOrdinaryDerivation b) * τ (σ (e (U i k)))) *
          Y' k j := by ac_rfl
      _ = (τ (e (V i k)) * τ (σ (e T))) * Y' k j := by rw [← h]
      _ = _ := by ac_rfl
  have hRadius : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y' := by
    have hMapY : Y' = (taylor (K := E) r).mapMatrix (Φ.mapMatrix Y) :=
      Matrix.ext fun i j => rfl
    rw [hMapY]
    exact le_matrixPowerSeriesRadius_taylorMapMatrix (K := E) (r := r) (Φ.mapMatrix Y)
  exact hRadius.trans (le_gaussPointFundamentalMatrix_radius_of_solution unitPos S hS V Y' hY'Unit hEq)

omit [CharZero K] in
private theorem gaussPointMatrixCappedRadius_zero_eq (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X]) :
    gaussPointMatrixCappedRadius T U 0 =
      min 1 (matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos T U)) := by
  have hRadius (r : ℝ≥0) (hr : 0 < r) (he : r = 1) :
      matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) =
        matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos T U) := by
    subst r
    rfl
  unfold gaussPointMatrixCappedRadius
  exact congrArg₂ min (by rw [Real.exp_zero, ENNReal.ofReal_one])
    (hRadius _ _ (by rw [Real.exp_zero, Real.toNNReal_one]))

set_option maxHeartbeats 1300000 in
/-- Pulling a rational connection back along a locally integral coordinate
map cannot decrease its capped radius at the unit Gauss point. -/
theorem gaussPointMatrixCappedRadius_le_of_rationalPullback
    (σ : RatFunc K →ₐ[K] RatFunc K)
    (hGauss : IsGaussPoint (K := K) 1
      (PowerSeries.constantCoeff (UnitGaussTarget K) (unitGaussRationalTaylor (σ RatFunc.X))))
    (hIntegral : ∀ n,
      ‖PowerSeries.coeff (UnitGaussTarget K) n (unitGaussRationalTaylor (σ RatFunc.X))‖ ≤ 1)
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hChange : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) * σ (algebraMap K[X] (RatFunc K) T) =
      algebraMap K[X] (RatFunc K) S * stage14_rationalOrdinaryDerivation (σ RatFunc.X) *
        σ (algebraMap K[X] (RatFunc K) (U i j))) :
    gaussPointMatrixCappedRadius T U 0 ≤ gaussPointMatrixCappedRadius S V 0 := by
  rw [gaussPointMatrixCappedRadius_zero_eq, gaussPointMatrixCappedRadius_zero_eq]
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  obtain ⟨hr₁, hrR⟩ := lt_min_iff.mp hr
  by_cases hr₀ : r = 0
  · simp [hr₀]
  refine le_min hr₁.le ?_
  exact le_generic_fundamental_radius_of_rationalPullback σ hGauss hIntegral T S hT hS U V hChange
    (pos_iff_ne_zero.mpr hr₀) (ENNReal.coe_lt_coe.mp hr₁) hrR

end EValuesFactorization
