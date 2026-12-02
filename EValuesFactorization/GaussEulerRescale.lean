import EValuesFactorization.ChristolGaussFrobenius
import EValuesFactorization.PowerSeriesRadiusRescale
import EValuesFactorization.TateDiskRescale

/-! Changing disk scale preserves the normalized Gauss-point Euler radius. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal ENNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization

section Gauss

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [Algebra K E] {r s : ℝ≥0} {t : E} {c : K}

omit [IsUltrametricDist K] in
/-- Rescaling the coordinate of a Gauss point rescales its Gauss radius. -/
theorem IsGaussPoint.rescale (ht : IsGaussPoint (K := K) r t) (hc : c ≠ 0)
    (hrs : r = ‖c‖₊ * s) :
    IsGaussPoint (K := K) s (t / algebraMap K E c) := by
  intro Q
  have hEval : (Q.comp (C c⁻¹ * X)).eval₂ (algebraMap K E) t =
      Q.eval₂ (algebraMap K E) (t / algebraMap K E c) := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, map_inv₀, div_eq_mul_inv, mul_comm t]
  rw [← hEval, ht, TateDisk.gaussNNNorm_comp_C_mul_X c⁻¹ (inv_ne_zero hc),
    nnnorm_inv, hrs, ← mul_assoc, inv_mul_cancel₀ (nnnorm_ne_zero_iff.mpr hc), one_mul]

variable [IsUltrametricDist E] [CompleteSpace E] [Fact (0 < r)] [Fact (0 < s)]

/-- Translation at the rescaled Gauss point commutes with the formal
rescaling substitution. -/
theorem taylor_translateToGaussPoint_rescale (ht : IsGaussPoint (K := K) r t)
    (hc : c ≠ 0) (hrs : r = ‖c‖₊ * s) (f : TateDisk K r) :
    TateDisk.taylor s (TateDisk.translateToGaussPoint (ht.rescale hc hrs) (TateDisk.rescale hrs f)) =
      PowerSeries.rescale (algebraMap K E c) (TateDisk.taylor r (TateDisk.translateToGaussPoint ht f)) := by
  let a := algebraMap K E c
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (PowerSeries.WithPiTopology.continuous_coeff E n).comp
          ((TateDisk.continuous_taylor s).comp ((TateDisk.isometry_translateToGaussPoint
            (ht.rescale hc hrs)).continuous.comp (TateDisk.isometry_rescale hrs).continuous))
      · exact continuous_const.mul ((PowerSeries.WithPiTopology.continuous_coeff E n).comp
          ((TateDisk.continuous_taylor r).comp (TateDisk.isometry_translateToGaussPoint ht).continuous))
  | ih P =>
      rw [TateDisk.rescale_coe, TateDisk.taylor_translateToGaussPoint_coe,
        TateDisk.taylor_translateToGaussPoint_coe]
      have ha : a ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hc
      let Q := (P : K[X]).map (algebraMap K E)
      have hPoly : Polynomial.taylor (t / a) (((P : K[X]).comp (C c * X)).map (algebraMap K E)) =
          (Polynomial.taylor t Q).comp (C a * X) := by
        simp only [Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, Q, Polynomial.comp_assoc]
        apply congrArg ((P : K[X]).map (algebraMap K E) |>.comp)
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp, mul_add, ← map_mul,
          show a * (t / a) = t by rw [mul_comm a, div_mul_cancel₀ _ ha]]
      change PowerSeries.coeff E n (Polynomial.toPowerSeries
        (Polynomial.taylor (t / a) (((P : K[X]).comp (C c * X)).map (algebraMap K E)))) =
        a ^ n * PowerSeries.coeff E n (Polynomial.toPowerSeries (Polynomial.taylor t Q))
      rw [hPoly, Polynomial.coeff_coe, Polynomial.coeff_coe, TateDisk.coeff_comp_C_mul_X]

end Gauss

section Fundamental

variable {E : Type*} [NontriviallyNormedField E] [CharZero E] {d : ℕ}

omit [CharZero E] in
private theorem derivative_rescale (a : E) (f : E⟦X⟧) :
    PowerSeries.derivative E (PowerSeries.rescale a f) =
      PowerSeries.C E a * PowerSeries.rescale a (PowerSeries.derivative E f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']
  ring

omit [CharZero E] in
private theorem rescale_localEuler (a t : E) (ha : a ≠ 0) (f : E⟦X⟧) :
    PowerSeries.rescale a ((PowerSeries.C E t + PowerSeries.X) * PowerSeries.derivative E f) =
      (PowerSeries.C E (t / a) + PowerSeries.X) *
        PowerSeries.derivative E (PowerSeries.rescale a f) := by
  have hC (b : E) : PowerSeries.rescale a (PowerSeries.C E b) = PowerSeries.C E b := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · subst n; simp
    · simp
  have hx : PowerSeries.rescale a (PowerSeries.X : E⟦X⟧) = PowerSeries.C E a * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with h
    · subst n; simp
    · simp
  have htc : PowerSeries.C E (t / a) * PowerSeries.C E a = PowerSeries.C E t := by
    rw [← map_mul, div_mul_cancel₀ _ ha]
  rw [map_mul, map_add, hC, hx, derivative_rescale, ← mul_assoc]
  simp only [add_mul, htc]
  ring

/-- The pinned Gauss-point matrix after scalar rescaling is the rescaled
formal solution at the original center. -/
theorem localEulerFundamentalMatrix_rescale {t a : E} (ht : t ≠ 0) (ha : a ≠ 0)
    (G : Matrix (Fin d) (Fin d) E⟦X⟧) :
    localEulerFundamentalMatrix (t / a) ((PowerSeries.rescale a).mapMatrix G) =
      (PowerSeries.rescale a).mapMatrix (localEulerFundamentalMatrix t G) := by
  let f := PowerSeries.rescale a
  let Y := localEulerFundamentalMatrix t G
  let W := f.mapMatrix Y
  have hY := localEulerFundamentalMatrix_equation ht G
  have hW : (PowerSeries.C E (t / a) + PowerSeries.X) • formalMatrixDerivative W =
      f.mapMatrix G * W := by
    have h := congrArg f.mapMatrix hY
    change f.mapMatrix ((PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative Y) =
      f.mapMatrix (G * Y) at h
    rw [map_mul] at h
    rw [← h]
    exact Matrix.ext fun i j => (rescale_localEuler a t ha (Y i j)).symm
  have hW₀ : (PowerSeries.constantCoeff E).mapMatrix W = 1 := by
    rw [← localEulerFundamentalMatrix_constantCoeff t G]
    ext i j : 1
    change PowerSeries.constantCoeff E (f (Y i j)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  have h := eq_localEulerFundamentalMatrix_mul_constantCoeff (div_ne_zero ht ha) _ W hW
  rw [hW₀, map_one, mul_one] at h
  exact h.symm

end Fundamental

section RescaledRadius

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E} {c : K} {d : ℕ}

/-- Changing the analytic disk scale rescales the normalization at the
Gauss point and divides the Taylor radius by the norm of the parameter. -/
theorem gaussPointEulerFundamentalMatrix_radius_rescale (ht : IsGaussPoint (K := K) r t)
    (hc : c ≠ 0) (hrs : r = ‖c‖₊ * s) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    matrixPowerSeriesRadius
      (gaussPointEulerFundamentalMatrix (ht.rescale hc hrs) ((TateDisk.rescale hrs).mapMatrix G)) =
      matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G) / (‖algebraMap K E c‖₊ : ℝ≥0∞) := by
  have ht₀ : t ≠ 0 := by
    intro h
    have hn := ht.nnnorm_eq
    rw [h, nnnorm_zero] at hn
    exact (Fact.out : 0 < r).ne' hn.symm
  have ha : algebraMap K E c ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hc
  let τ := (TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)
  let τ' := (TateDisk.taylor s).comp (TateDisk.translateToGaussPoint (ht.rescale hc hrs))
  have hG : τ'.mapMatrix ((TateDisk.rescale hrs).mapMatrix G) =
      (PowerSeries.rescale (algebraMap K E c)).mapMatrix (τ.mapMatrix G) :=
    Matrix.ext fun i j => taylor_translateToGaussPoint_rescale ht hc hrs (G i j)
  unfold gaussPointEulerFundamentalMatrix
  change matrixPowerSeriesRadius
    (localEulerFundamentalMatrix (t / algebraMap K E c) (τ'.mapMatrix ((TateDisk.rescale hrs).mapMatrix G))) = _
  rw [hG, localEulerFundamentalMatrix_rescale ht₀ ha, matrixPowerSeriesRadius_rescale ha]

end RescaledRadius
end EValuesFactorization
