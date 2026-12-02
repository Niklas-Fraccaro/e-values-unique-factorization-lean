import EValuesFactorization.TateDiskTaylor

/-! Rotation of a closed Tate disk by a scalar of norm one. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries PowerSeries.WithPiTopology Topology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {r : ℝ≥0} [Fact (0 < r)] {u : K}

private def rotatePolynomial (u : K) : GaussPolynomial K r →+* GaussPolynomial K r :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C u * Polynomial.X)

omit [IsUltrametricDist K] [Fact (0 < r)] in
private theorem coeff_rotatePolynomial (P : GaussPolynomial K r) (n : ℕ) :
    (rotatePolynomial u P : K[X]).coeff n = u ^ n * (P : K[X]).coeff n := by
  change ((P : K[X]).comp (Polynomial.C u * Polynomial.X)).coeff n = _
  rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum]
  simp_rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  rw [Polynomial.sum, Finset.sum_eq_single n]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj, Ne.symm hj]
  · intro hn
    simp [Polynomial.not_mem_support_iff.mp hn]

omit [IsUltrametricDist K] [Fact (0 < r)] in
private theorem gaussNNNorm_rotatePolynomial (hu : ‖u‖₊ = 1) (P : GaussPolynomial K r) :
    gaussNNNorm r (rotatePolynomial u P : K[X]) = gaussNNNorm r (P : K[X]) := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hs : (rotatePolynomial u P : K[X]).support = (P : K[X]).support := by
    ext n
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, coeff_rotatePolynomial, mul_ne_zero_iff]
    exact ⟨And.right, fun hc => ⟨pow_ne_zero n hu₀, hc⟩⟩
  simp only [gaussNNNorm, hs, coeff_rotatePolynomial, nnnorm_mul, nnnorm_pow, hu, one_pow, one_mul]

private theorem isometry_rotatePolynomial (hu : ‖u‖₊ = 1) :
    Isometry (rotatePolynomial (r := r) u) := by
  apply Isometry.of_dist_eq
  intro P Q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm r (rotatePolynomial u (P - Q) : K[X]) : ℝ) =
    (gaussNNNorm r ((P - Q : GaussPolynomial K r) : K[X]) : ℝ)
  exact_mod_cast gaussNNNorm_rotatePolynomial hu (P - Q)

/-- Substitution by `uX` on the closed Tate disk when `u` has norm one. -/
def rotate (hu : ‖u‖₊ = 1) : TateDisk K r →+* TateDisk K r :=
  mapRingHom (rotatePolynomial u) (isometry_rotatePolynomial hu).continuous

theorem isometry_rotate (hu : ‖u‖₊ = 1) : Isometry (rotate (r := r) hu) :=
  (isometry_rotatePolynomial hu).completion_map

@[simp] theorem rotate_coe (hu : ‖u‖₊ = 1) (P : GaussPolynomial K r) :
    rotate hu (P : TateDisk K r) =
      (↑(show GaussPolynomial K r from (P : K[X]).comp (Polynomial.C u * Polynomial.X)) : TateDisk K r) :=
  UniformSpace.Completion.map_coe (isometry_rotatePolynomial hu).uniformContinuous P

omit [IsUltrametricDist K] [Fact (0 < r)] in
/-- Polynomial rotation scales the coefficient of degree `n` by `u ^ n`. -/
theorem coeff_comp_C_mul_X (u : K) (P : K[X]) (n : ℕ) :
    (P.comp (Polynomial.C u * Polynomial.X)).coeff n = u ^ n * P.coeff n :=
  coeff_rotatePolynomial (r := 1) (show GaussPolynomial K 1 from P) n

/-- Analytic rotation commutes with the formal Taylor embedding. -/
theorem taylor_rotate [CompleteSpace K] (hu : ‖u‖₊ = 1) (a : TateDisk K r) :
    taylor r (rotate hu a) = PowerSeries.rescale u (taylor r a) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · exact (PowerSeries.WithPiTopology.continuous_coeff K n).comp
        ((continuous_taylor r).comp (isometry_rotate hu).continuous)
    · exact continuous_const.mul
        ((PowerSeries.WithPiTopology.continuous_coeff K n).comp (continuous_taylor r))
  | ih P =>
    change PowerSeries.coeff K n (taylor r (UniformSpace.Completion.map
      (rotatePolynomial u) (P : TateDisk K r))) = _
    rw [UniformSpace.Completion.map_coe (isometry_rotatePolynomial hu).uniformContinuous,
      coeff_taylor_coe, coeff_taylor_coe, coeff_rotatePolynomial]

end EValuesFactorization.TateDisk
