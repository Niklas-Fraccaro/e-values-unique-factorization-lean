import EValuesFactorization.FormalPowerDownsampling

/-! Analytic descent along a power cover of closed Tate disks. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries PowerSeries.WithPiTopology LaurentSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]

private def polynomialDownsample (p : GaussPolynomial K r) : GaussPolynomial K (r ^ m) :=
  (p : K[X]).contract m

omit [IsUltrametricDist K] [Fact (0 < r)] [Fact (0 < r ^ m)] in
private theorem gaussNNNorm_polynomialDownsample_le (hm : 0 < m) (p : GaussPolynomial K r) :
    gaussNNNorm (r ^ m) (polynomialDownsample (m := m) p : K[X]) ≤
      gaussNNNorm r (p : K[X]) := by
  apply Finset.sup_le
  intro n _
  change ‖((p : K[X]).contract m).coeff n‖₊ * (r ^ m) ^ n ≤ gaussNNNorm r (p : K[X])
  rw [Polynomial.coeff_contract hm.ne', ← pow_mul, Nat.mul_comm m n]
  exact gaussNNNorm_coeff_le r (p : K[X]) _

private theorem polynomialDownsample_lipschitz (hm : 0 < m) :
    LipschitzWith 1 (polynomialDownsample (K := K) (r := r) (m := m)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have hsub : polynomialDownsample (m := m) p - polynomialDownsample (m := m) q =
      polynomialDownsample (m := m) (p - q) := by
    change (p : K[X]).contract m - (q : K[X]).contract m =
      ((p : K[X]) - (q : K[X])).contract m
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_sub, Polynomial.coeff_contract hm.ne', Polynomial.coeff_contract hm.ne',
      Polynomial.coeff_contract hm.ne']
    exact (Polynomial.coeff_sub (p : K[X]) (q : K[X]) (n * m)).symm
  rw [hsub]
  exact_mod_cast gaussNNNorm_polynomialDownsample_le hm (p - q)

/-- Retaining degrees divisible by `m` acts continuously from the disk of
radius `r` to the disk of radius `r ^ m`. -/
def downsample (a : TateDisk K r) : TateDisk K (r ^ m) :=
  UniformSpace.Completion.map polynomialDownsample a

private theorem downsample_coe (hm : 0 < m) (p : GaussPolynomial K r) :
    downsample (m := m) (p : TateDisk K r) =
      (polynomialDownsample (m := m) p : TateDisk K (r ^ m)) :=
  UniformSpace.Completion.map_coe (polynomialDownsample_lipschitz hm).uniformContinuous p

/-- Analytic downsampling retains exactly the prescribed formal Taylor coefficients. -/
theorem taylor_downsample [CompleteSpace K] (hm : 0 < m) (a : TateDisk K r) :
    taylor (r ^ m) (downsample a) = downsamplePowerSeries m (taylor r a) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_downsamplePowerSeries]
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (PowerSeries.WithPiTopology.continuous_coeff K n).comp
          ((continuous_taylor (r ^ m)).comp UniformSpace.Completion.continuous_map)
      · exact (PowerSeries.WithPiTopology.continuous_coeff K (m * n)).comp (continuous_taylor r)
  | ih p =>
      rw [downsample_coe hm, coeff_taylor_coe, coeff_taylor_coe]
      simpa only [Nat.mul_comm m n] using Polynomial.coeff_contract hm.ne' (p : K[X]) n

/-- A function descends along the analytic power cover precisely when its
Taylor expansion is supported in multiples of the cover degree. -/
theorem mem_range_expand_iff [CompleteSpace K] (hm : 0 < m) (a : TateDisk K r) :
    a ∈ Set.range (expand K r m hm) ↔
      ∀ n : ℕ, ¬ m ∣ n → PowerSeries.coeff K n (taylor r a) = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ n hn
    rw [coeff_taylor_expand r m hm, if_neg hn]
  · intro hs
    refine ⟨downsample a, taylor_injective r (PowerSeries.ext fun n => ?_)⟩
    rw [coeff_taylor_expand r m hm, taylor_downsample hm]
    split_ifs with hn
    · rw [coeff_downsamplePowerSeries, Nat.mul_div_cancel' hn]
    · exact (hs n hn).symm

/-- Downsampling preserves the value at the center. -/
theorem evalAtZero_downsample [CompleteSpace K] (hm : 0 < m) (a : TateDisk K r) :
    evalAtZero (r ^ m) (downsample a) = evalAtZero r a := by
  rw [← constantCoeff_taylor, taylor_downsample hm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_downsamplePowerSeries, mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_taylor]

/-- A formally descended quotient of analytic functions is again a quotient on
the descended disk. A denominator nonzero at the center stays nonzero there. -/
theorem downsample_quotient [CompleteSpace K] (hm : 0 < m)
    (a b : TateDisk K r) (g h : K⟦X⟧) (hb : evalAtZero r b ≠ 0)
    (he : formalLaurentExpand K m hm (g : K⸨X⸩) = (h : K⸨X⸩))
    (hquot : taylor r a = taylor r b * h) :
    evalAtZero (r ^ m) (downsample b) ≠ 0 ∧
      taylor (r ^ m) (downsample a) = taylor (r ^ m) (downsample b) * g := by
  constructor
  · rwa [evalAtZero_downsample hm]
  · rw [taylor_downsample hm, taylor_downsample hm, hquot]
    exact downsamplePowerSeries_mul_of_formalLaurentExpand hm _ g h he

end EValuesFactorization.TateDisk
