import EValuesFactorization.TateGaussRadiusTarget
import EValuesFactorization.FrobeniusGaussTranslation

/-! The meromorphic Euler derivation has Gauss operator norm at most one. -/

noncomputable section

open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E}

/-- The derivative of a meromorphic fraction has the same reciprocal-radius
operator bound as differentiation on the closed Tate disk. -/
theorem norm_evalMeromorphicAtGauss_derivative_mul_le (hs : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : Meromorphic K r) :
    ‖evalMeromorphicAtGauss hs ht (meromorphicDerivation f)‖ * (s : ℝ) ≤
      ‖evalMeromorphicAtGauss hs ht f‖ := by
  let e := evalMeromorphicAtGauss hs ht
  let ι := algebraMap (TateDisk K r) (Meromorphic K r)
  let D : Derivation K (Meromorphic K r) (Meromorphic K r) := meromorphicDerivation
  have hAnalytic (a : TateDisk K r) : ‖e (D (ι a))‖ * (s : ℝ) ≤ ‖e (ι a)‖ := by
    change ‖e (meromorphicDerivation (algebraMap (TateDisk K r) (Meromorphic K r) a))‖ * (s : ℝ) ≤ _
    rw [meromorphicDerivation_algebraMap, norm_evalMeromorphicAtGauss_algebraMap,
      norm_evalMeromorphicAtGauss_algebraMap, restrict_derivative]
    exact norm_derivative_mul_le (restrict hs a)
  obtain ⟨P, Q, hQ, hF⟩ := IsFractionRing.div_surjective (A := TateDisk K r) f
  have hQ₀ : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hιQ : ι Q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hQe : 0 < ‖e (ι Q)‖ := norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr hιQ)
  have hProd : f * ι Q = ι P := by
    rw [← hF, div_mul_cancel₀ _ hιQ]
  have hEval : e f * e (ι Q) = e (ι P) := by rw [← map_mul, hProd]
  have hD₁ : D f * ι Q = D (ι P) - f * D (ι Q) := by
    have h := congrArg D hProd
    change D (f * ι Q) = D (ι P) at h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (ι Q)] at h
    exact eq_sub_of_add_eq' h
  have hD₂ : e (D f) * e (ι Q) = e (D (ι P)) - e f * e (D (ι Q)) := by
    rw [← map_mul, hD₁, map_sub, map_mul]
  change ‖e (D f)‖ * (s : ℝ) ≤ ‖e f‖
  apply (mul_le_mul_right hQe).mp
  calc
    _ = ‖e (D f) * e (ι Q)‖ * (s : ℝ) := by rw [_root_.norm_mul]; ring
    _ ≤ max ‖e (D (ι P))‖ ‖e f * e (D (ι Q))‖ * (s : ℝ) := by
      rw [hD₂]
      apply mul_le_mul_of_nonneg_right _ s.coe_nonneg
      simpa only [sub_eq_add_neg, norm_neg] using
        IsUltrametricDist.norm_add_le_max (e (D (ι P))) (-(e f * e (D (ι Q))))
    _ ≤ ‖e f‖ * ‖e (ι Q)‖ := by
      rw [max_mul_of_nonneg _ _ s.coe_nonneg]
      apply max_le
      · rw [← _root_.norm_mul, hEval]
        exact hAnalytic P
      · rw [_root_.norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAnalytic Q) (norm_nonneg _)

theorem evalMeromorphicAtGauss_X (hs : s ≤ r) (ht : IsGaussPoint (K := K) s t) :
    evalMeromorphicAtGauss hs ht (meromorphicX (K := K) (r := r)) = t := by
  rw [evalMeromorphicAtGauss, RingHom.comp_apply, meromorphicX, meromorphicTaylorAtGauss_algebraMap,
    restrictedTaylorAtGauss_X]
  simp

/-- The Euler derivation is contractive in the Gauss norm of meromorphic functions. -/
theorem norm_evalMeromorphicAtGauss_euler_le (hs : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : Meromorphic K r) :
    ‖evalMeromorphicAtGauss hs ht (meromorphicX * meromorphicDerivation f)‖ ≤
      ‖evalMeromorphicAtGauss hs ht f‖ := by
  rw [map_mul, evalMeromorphicAtGauss_X hs ht, _root_.norm_mul, mul_comm,
    show ‖t‖ = (s : ℝ) from NNReal.eq_iff.mp ht.nnnorm_eq]
  exact norm_evalMeromorphicAtGauss_derivative_mul_le hs ht f

end EValuesFactorization.TateDisk
