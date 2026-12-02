import EValuesFactorization.TateDiskRotation

/-! Isometric changes of scale between closed Tate disks. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r s : ℝ≥0}
  [Fact (0 < r)] [Fact (0 < s)] {c : K}

private def rescalePolynomial (c : K) : GaussPolynomial K r →+* GaussPolynomial K s :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)

omit [IsUltrametricDist K] [Fact (0 < r)] [Fact (0 < s)] in
/-- Rescaling the polynomial variable changes its Gauss radius by the norm
of the factor. -/
theorem gaussNNNorm_comp_C_mul_X (c : K) (hc : c ≠ 0) (s : ℝ≥0) (P : K[X]) :
    gaussNNNorm s (P.comp (C c * X)) = gaussNNNorm (‖c‖₊ * s) P := by
  have hs : (P.comp (C c * X)).support = P.support := by
    ext n
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, coeff_comp_C_mul_X, mul_ne_zero_iff]
    exact ⟨And.right, fun hn => ⟨pow_ne_zero n hc, hn⟩⟩
  simp only [gaussNNNorm, hs, coeff_comp_C_mul_X, nnnorm_mul, nnnorm_pow, mul_pow]
  congr 1
  funext n
  ring

omit [IsUltrametricDist K] [Fact (0 < s)] in
private theorem scalar_ne_zero_of_rescale_radius (hr : r = ‖c‖₊ * s) : c ≠ 0 := by
  intro h
  exact (Fact.out : 0 < r).ne' (by simp [hr, h])

private theorem isometry_rescalePolynomial (hr : r = ‖c‖₊ * s) :
    Isometry (rescalePolynomial (r := r) (s := s) c) := by
  apply Isometry.of_dist_eq
  intro P Q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm s (((P - Q : GaussPolynomial K r) : K[X]).comp (C c * X)) : ℝ) =
    (gaussNNNorm r ((P - Q : GaussPolynomial K r) : K[X]) : ℝ)
  rw [gaussNNNorm_comp_C_mul_X c (scalar_ne_zero_of_rescale_radius hr), ← hr]

/-- Substituting `cX` identifies the analytic disks at the corresponding scales. -/
def rescale (hr : r = ‖c‖₊ * s) : TateDisk K r →+* TateDisk K s :=
  mapRingHom (rescalePolynomial c) (isometry_rescalePolynomial hr).continuous

theorem isometry_rescale (hr : r = ‖c‖₊ * s) : Isometry (rescale hr) :=
  (isometry_rescalePolynomial hr).completion_map

@[simp] theorem rescale_coe (hr : r = ‖c‖₊ * s) (P : GaussPolynomial K r) :
    rescale hr (P : TateDisk K r) =
      (↑(show GaussPolynomial K s from (P : K[X]).comp (C c * X)) : TateDisk K s) :=
  UniformSpace.Completion.map_coe (isometry_rescalePolynomial hr).uniformContinuous P

private theorem inv_rescale_radius (hr : r = ‖c‖₊ * s) : s = ‖c⁻¹‖₊ * r := by
  rw [nnnorm_inv, hr, ← mul_assoc, inv_mul_cancel₀ (nnnorm_ne_zero_iff.mpr (scalar_ne_zero_of_rescale_radius hr)),
    one_mul]

/-- Inverse rescaling returns the original function throughout the disk. -/
theorem rescale_inv_rescale (hr : r = ‖c‖₊ * s) (f : TateDisk K r) :
    rescale (inv_rescale_radius hr) (rescale hr f) = f := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((isometry_rescale (inv_rescale_radius hr)).continuous.comp
        (isometry_rescale hr).continuous) continuous_id
  | ih P =>
      rw [rescale_coe, rescale_coe]
      apply congrArg ((↑) : GaussPolynomial K r → TateDisk K r)
      change ((P : K[X]).comp (C c * X)).comp (C c⁻¹ * X) = P
      rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (scalar_ne_zero_of_rescale_radius hr), map_one, one_mul, comp_X]

/-- Taylor expansion commutes with the isometric change of scale. -/
theorem taylor_rescale [CompleteSpace K] (hr : r = ‖c‖₊ * s) (f : TateDisk K r) :
    taylor s (rescale hr f) = PowerSeries.rescale c (taylor r f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((PowerSeries.WithPiTopology.continuous_coeff K n).comp
        ((continuous_taylor s).comp (isometry_rescale hr).continuous))
        (continuous_const.mul
          ((PowerSeries.WithPiTopology.continuous_coeff K n).comp (continuous_taylor r)))
  | ih P => rw [rescale_coe, coeff_taylor_coe, coeff_taylor_coe, coeff_comp_C_mul_X]

end EValuesFactorization.TateDisk
