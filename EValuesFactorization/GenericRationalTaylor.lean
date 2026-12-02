import EValuesFactorization.GaussNorm
import EValuesFactorization.PowerSeriesGaugeRadius
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.Basic

/-! Rational Taylor expansions and analytic matrix gauges at a Gauss point. -/

noncomputable section

open Polynomial
open scoped PowerSeries Topology NNReal ENNReal

namespace EValuesFactorization

variable {K E : Type*} [NormedField K] [NontriviallyNormedField E] [Algebra K E]

/-- At a Gauss point of radius `r`, polynomial evaluation realizes the weighted Gauss norm. -/
def IsGaussPoint (r : ℝ≥0) (t : E) : Prop :=
  ∀ P : K[X], ‖P.eval₂ (algebraMap K E) t‖₊ = gaussNNNorm r P

/-- The polynomial expansion in the local coordinate at `t`. -/
def polynomialTaylorAt (t : E) : K[X] →+* E⟦X⟧ :=
  coeToPowerSeries.ringHom.comp ((taylorAlgHom t).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap K E)))

theorem coeff_polynomialTaylorAt (t : E) (P : K[X]) (n : ℕ) :
    PowerSeries.coeff E n (polynomialTaylorAt t P) =
      (hasseDeriv n P).eval₂ (algebraMap K E) t := by
  have hmap : hasseDeriv n (P.map (algebraMap K E)) =
      (hasseDeriv n P).map (algebraMap K E) := by
    ext m
    simp only [hasseDeriv_coeff, coeff_map, map_mul, map_natCast]
  change PowerSeries.coeff E n (↑(taylor t (P.map (algebraMap K E)))) = _
  rw [coeff_coe, taylor_coeff, hmap, eval_map]

theorem constantCoeff_polynomialTaylorAt (t : E) (P : K[X]) :
    PowerSeries.constantCoeff E (polynomialTaylorAt t P) = P.eval₂ (algebraMap K E) t := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_polynomialTaylorAt,
    hasseDeriv_zero, LinearMap.id_apply]

theorem gaussNNNorm_hasseDeriv_mul_pow_le [IsUltrametricDist K] (r : ℝ≥0) (P : K[X]) (n : ℕ) :
    gaussNNNorm r (hasseDeriv n P) * r ^ n ≤ gaussNNNorm r P := by
  change ((hasseDeriv n P).support.sup fun m => ‖(hasseDeriv n P).coeff m‖₊ * r ^ m) *
    r ^ n ≤ gaussNNNorm r P
  rw [NNReal.finset_sup_mul]
  apply Finset.sup_le
  intro m _
  rw [hasseDeriv_coeff, nnnorm_mul, mul_assoc, mul_assoc, ← pow_add]
  exact (mul_le_of_le_one_left (zero_le _) (IsUltrametricDist.nnnorm_natCast_le_one K _)).trans
    (gaussNNNorm_coeff_le r P (m + n))

theorem coeff_polynomialTaylorAt_weight_le [IsUltrametricDist K] {r : ℝ≥0} {t : E}
    (ht : IsGaussPoint (K := K) r t) (P : K[X]) (n : ℕ) :
    ‖PowerSeries.coeff E n (polynomialTaylorAt t P)‖₊ * r ^ n ≤
      ‖PowerSeries.constantCoeff E (polynomialTaylorAt t P)‖₊ := by
  rw [coeff_polynomialTaylorAt, constantCoeff_polynomialTaylorAt, ht, ht]
  exact gaussNNNorm_hasseDeriv_mul_pow_le r P n

private theorem constantCoeff_polynomialTaylorAt_ne_zero {r : ℝ≥0} (hr : 0 < r)
    {t : E} (ht : IsGaussPoint (K := K) r t) {P : K[X]} (hP : P ≠ 0) :
    PowerSeries.constantCoeff E (polynomialTaylorAt t P) ≠ 0 := by
  intro h
  apply hP
  apply eq_zero_of_gaussNNNorm_eq_zero hr
  rw [← ht, ← constantCoeff_polynomialTaylorAt, h, nnnorm_zero]

private theorem isUnit_polynomialTaylorAt {r : ℝ≥0} (hr : 0 < r)
    {t : E} (ht : IsGaussPoint (K := K) r t) (P : nonZeroDivisors K[X]) :
    IsUnit (polynomialTaylorAt (K := K) t ↑P) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
    (constantCoeff_polynomialTaylorAt_ne_zero hr ht (nonZeroDivisors.ne_zero P.property)))

/-- Every polynomial denominator is invertible as a formal Taylor series at a Gauss point. -/
def rationalTaylorAt {r : ℝ≥0} (hr : 0 < r) {t : E}
    (ht : IsGaussPoint (K := K) r t) : RatFunc K →+* E⟦X⟧ :=
  IsLocalization.lift (isUnit_polynomialTaylorAt hr ht)

@[simp] theorem rationalTaylorAt_algebraMap {r : ℝ≥0} (hr : 0 < r) {t : E}
    (ht : IsGaussPoint (K := K) r t) (P : K[X]) :
    rationalTaylorAt hr ht (algebraMap K[X] (RatFunc K) P) = polynomialTaylorAt t P :=
  IsLocalization.lift_eq (isUnit_polynomialTaylorAt hr ht) P

private theorem powerSeriesRadius_polynomialTaylorAt (t : E) (P : K[X]) :
    powerSeriesRadius (polynomialTaylorAt t P) = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [Filter.eventually_gt_atTop (taylor t (P.map (algebraMap K E))).natDegree]
    with n hn
  apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero E
  change PowerSeries.coeff E n (↑(taylor t (P.map (algebraMap K E)))) = 0
  rw [coeff_coe]
  exact coeff_eq_zero_of_natDegree_lt hn

variable [IsUltrametricDist K] [IsUltrametricDist E]

/-- Rational functions have analytic Taylor expansions on the open disk of the Gauss radius. -/
theorem le_powerSeriesRadius_rationalTaylorAt {r : ℝ≥0} (hr : 0 < r) {t : E}
    (ht : IsGaussPoint (K := K) r t) (f : RatFunc K) :
    (r : ℝ≥0∞) ≤ powerSeriesRadius (rationalTaylorAt hr ht f) := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) f
  rw [← IsFractionRing.mk'_mk_eq_div hQ]
  have hQ₀ := constantCoeff_polynomialTaylorAt_ne_zero hr ht (nonZeroDivisors.ne_zero hQ)
  have hFormula : rationalTaylorAt hr ht (IsLocalization.mk' (RatFunc K) P ⟨Q, hQ⟩) =
      (polynomialTaylorAt t Q)⁻¹ * polynomialTaylorAt t P := by
    have h := (IsLocalization.lift_mk'_spec (S := RatFunc K) (isUnit_polynomialTaylorAt hr ht)
      P ((polynomialTaylorAt t Q)⁻¹ * polynomialTaylorAt t P) ⟨Q, hQ⟩).mpr
    apply h
    change polynomialTaylorAt t P =
      polynomialTaylorAt t Q * ((polynomialTaylorAt t Q)⁻¹ * polynomialTaylorAt t P)
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hQ₀, one_mul]
  rw [hFormula]
  have hInv := le_powerSeriesRadius_inv_of_dominantConstant (polynomialTaylorAt t Q) r hQ₀
    (coeff_polynomialTaylorAt_weight_le ht Q)
  have hPol : (r : ℝ≥0∞) ≤ powerSeriesRadius (polynomialTaylorAt t P) := by
    rw [powerSeriesRadius_polynomialTaylorAt]
    exact le_top
  exact (le_min hInv hPol).trans (min_le_powerSeriesRadius_mul _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem le_matrixPowerSeriesRadius_rationalTaylorAt {r : ℝ≥0} (hr : 0 < r) {t : E}
    (ht : IsGaussPoint (K := K) r t) (P : Matrix ι ι (RatFunc K)) :
    (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius ((rationalTaylorAt hr ht).mapMatrix P) := by
  refine le_iInf fun i => le_iInf fun j => ?_
  exact le_powerSeriesRadius_rationalTaylorAt hr ht (P i j)

/-- A rational matrix gauge and its inverse are analytic at a Gauss point,
so both sides of the gauge formula have the same truncated radius. -/
theorem truncate_matrixPowerSeriesRadius_eq_of_rationalGauge {r : ℝ≥0} (hr : 0 < r)
    {t : E} (ht : IsGaussPoint (K := K) r t) (P Q : (Matrix ι ι (RatFunc K))ˣ)
    (Y : Matrix ι ι E⟦X⟧) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      ((rationalTaylorAt hr ht).mapMatrix (P : Matrix ι ι (RatFunc K)) * Y *
        (rationalTaylorAt hr ht).mapMatrix (Q : Matrix ι ι (RatFunc K)))) =
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) := by
  let taylorMatrix : Matrix ι ι (RatFunc K) →+* Matrix ι ι E⟦X⟧ :=
    (rationalTaylorAt hr ht).mapMatrix
  have hRadius (F : Matrix ι ι (RatFunc K)) :
      (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (taylorMatrix F) :=
    le_matrixPowerSeriesRadius_rationalTaylorAt hr ht F
  have h := truncate_matrixPowerSeriesRadius_eq_of_gauge r (Units.map taylorMatrix.toMonoidHom P)
    (Units.map taylorMatrix.toMonoidHom Q) Y
    (by simpa only [Units.coe_map] using hRadius ↑P)
    (by simpa only [Units.coe_map_inv] using hRadius ↑P⁻¹)
    (by simpa only [Units.coe_map] using hRadius ↑Q)
    (by simpa only [Units.coe_map_inv] using hRadius ↑Q⁻¹)
  simpa only [Units.coe_map] using h

end EValuesFactorization
