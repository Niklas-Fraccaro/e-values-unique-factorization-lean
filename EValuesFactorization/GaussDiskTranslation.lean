import EValuesFactorization.CompletedGaussPoint
import EValuesFactorization.TateDiskTaylor

/-! Analytic translation from the origin to a Gauss point at the same radius. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal PowerSeries PowerSeries.WithPiTopology Topology

namespace EValuesFactorization.TateDisk

open UniformSpace.Completion

variable {K E : Type*} [NormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {r : ℝ≥0} [Fact (0 < r)] {t : E}

private def translatePolynomial (t : E) : GaussPolynomial K r →+* GaussPolynomial E r :=
  (taylorAlgHom t).toRingHom.comp (Polynomial.mapRingHom (algebraMap K E))

omit [IsUltrametricDist E] [CompleteSpace E] [Fact (0 < r)] in
private theorem gaussNNNorm_translatePolynomial (ht : IsGaussPoint (K := K) r t)
    (P : GaussPolynomial K r) :
    gaussNNNorm r (translatePolynomial t P : E[X]) = gaussNNNorm r (P : K[X]) := by
  have hConst : ‖PowerSeries.constantCoeff E (polynomialTaylorAt t (P : K[X]))‖₊ =
      gaussNNNorm r (P : K[X]) :=
    (congrArg NNNorm.nnnorm (constantCoeff_polynomialTaylorAt t (P : K[X]))).trans (ht P)
  have hSeries : polynomialTaylorAt t (P : K[X]) =
      Polynomial.toPowerSeries (translatePolynomial t P : E[X]) := rfl
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    have h := coeff_polynomialTaylorAt_weight_le ht P n
    rw [hConst, hSeries, Polynomial.coeff_coe] at h
    exact h
  · rw [← hConst, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSeries, Polynomial.coeff_coe]
    have h := gaussNNNorm_coeff_le r (translatePolynomial t P : E[X]) 0
    simpa only [pow_zero, mul_one] using h

omit [CompleteSpace E] in
private theorem isometry_translatePolynomial (ht : IsGaussPoint (K := K) r t) :
    Isometry (translatePolynomial (K := K) (r := r) t) := by
  apply Isometry.of_dist_eq
  intro P Q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm r (translatePolynomial t (P - Q) : E[X]) : ℝ) =
    (gaussNNNorm r ((P - Q : GaussPolynomial K r) : K[X]) : ℝ)
  exact_mod_cast gaussNNNorm_translatePolynomial ht (P - Q)

/-- Substituting `t + X` at a Gauss point preserves the completed closed disk and its radius. -/
def translateToGaussPoint (ht : IsGaussPoint (K := K) r t) : TateDisk K r →+* TateDisk E r :=
  mapRingHom (translatePolynomial t) (isometry_translatePolynomial ht).continuous

omit [CompleteSpace E] in
theorem isometry_translateToGaussPoint (ht : IsGaussPoint (K := K) r t) :
    Isometry (translateToGaussPoint ht) :=
  (isometry_translatePolynomial ht).completion_map

@[simp] theorem taylor_translateToGaussPoint_coe (ht : IsGaussPoint (K := K) r t)
    (P : GaussPolynomial K r) :
    taylor r (translateToGaussPoint ht (P : TateDisk K r)) =
      polynomialTaylorAt t (P : K[X]) := by
  change taylor r (UniformSpace.Completion.map (translatePolynomial t) (P : TateDisk K r)) = _
  rw [UniformSpace.Completion.map_coe (isometry_translatePolynomial ht).uniformContinuous,
    taylor_coe]
  exact rfl

/-- Evaluation at the Gauss point is the constant term of the translated Taylor expansion. -/
def evalGaussPoint (ht : IsGaussPoint (K := K) r t) : TateDisk K r →+* E :=
  (PowerSeries.constantCoeff E).comp ((taylor r).comp (translateToGaussPoint ht))

theorem norm_evalGaussPoint (ht : IsGaussPoint (K := K) r t) (f : TateDisk K r) :
    ‖evalGaussPoint ht f‖ = ‖f‖ := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq _ continuous_norm
      exact ((PowerSeries.WithPiTopology.continuous_constantCoeff E).comp
        ((continuous_taylor r).comp (isometry_translateToGaussPoint ht).continuous)).norm
  | ih P =>
      change ‖PowerSeries.constantCoeff E (taylor r (translateToGaussPoint ht
        (P : TateDisk K r)))‖ = ‖(P : TateDisk K r)‖
      rw [taylor_translateToGaussPoint_coe, constantCoeff_polynomialTaylorAt, norm_coe]
      exact congrArg NNReal.toReal (ht P)

theorem isometry_evalGaussPoint (ht : IsGaussPoint (K := K) r t) :
    Isometry (evalGaussPoint ht) := by
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm, ← map_sub, norm_evalGaussPoint, dist_eq_norm]

/-- The formal expansion of a disk element at the Gauss center has at least the same radius. -/
theorem le_powerSeriesRadius_taylor_translateToGaussPoint (ht : IsGaussPoint (K := K) r t)
    (f : TateDisk K r) :
    (r : ℝ≥0∞) ≤ powerSeriesRadius (taylor r (translateToGaussPoint ht f)) := by
  let g := translateToGaussPoint ht f
  let p := FormalMultilinearSeries.ofScalars E (fun n => PowerSeries.coeff E n (taylor r g))
  have hCoeff (n : ℕ) : ‖p n‖ * (r : ℝ) ^ n ≤ ‖g‖ := by
    change ‖FormalMultilinearSeries.ofScalars E (fun j => PowerSeries.coeff E j (taylor r g)) n‖ *
      (r : ℝ) ^ n ≤ ‖g‖
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact weighted_taylor_coeff_le r g n
  exact p.le_radius_of_bound ‖g‖ hCoeff

section Canonical

variable {k : Type*} [NontriviallyNormedField k] [IsUltrametricDist k]

/-- The closed disk maps isometrically to the disk over the canonical completed Gauss field. -/
def translateToCanonicalGaussPoint (hr : 0 < r) :
    TateDisk k r →+* TateDisk (CompletedGaussField k hr) r :=
  translateToGaussPoint (CompletedGaussField.isGaussPoint hr)

end Canonical

end EValuesFactorization.TateDisk
