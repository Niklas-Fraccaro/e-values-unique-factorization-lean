import EValuesFactorization.PowerSeriesGaugeRadius
import EValuesFactorization.TateDiskTaylor

/-! A formal series of larger ordinary radius defines an element of the closed Tate disk. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal PowerSeries PowerSeries.WithPiTopology Topology

namespace EValuesFactorization.TateDisk

open UniformSpace.Completion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

private def monomialInDisk (r : ℝ≥0) [Fact (0 < r)] (n : ℕ) (c : K) : TateDisk K r :=
  let P : GaussPolynomial K r := monomial n c
  ↑P

omit [CompleteSpace K] in
private theorem norm_monomialInDisk (r : ℝ≥0) [Fact (0 < r)] (n : ℕ) (c : K) :
    ‖monomialInDisk r n c‖ = ‖c‖ * (r : ℝ) ^ n := by
  unfold monomialInDisk
  rw [norm_coe]
  change (gaussNNNorm r (monomial n c) : ℝ) = _
  by_cases hc : c = 0
  · simp [hc]
  · simp only [gaussNNNorm, support_monomial n hc, Finset.sup_singleton, coeff_monomial_same,
      NNReal.coe_mul, coe_nnnorm, NNReal.coe_pow]

/-- Every closed disk strictly inside the ordinary convergence radius admits the series as an
element of its Tate algebra. -/
theorem exists_taylor_eq_of_lt_powerSeriesRadius (f : K⟦X⟧)
    (h : (r : ℝ≥0∞) < powerSeriesRadius f) :
    ∃ a : TateDisk K r, taylor r a = f := by
  let g (n : ℕ) := monomialInDisk r n (PowerSeries.coeff K n f)
  have hNorm : Summable fun n => ‖g n‖ := by
    simp only [g, norm_monomialInDisk]
    have hs := FormalMultilinearSeries.summable_norm_mul_pow
      (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)) h
    simpa only [FormalMultilinearSeries.ofScalars_norm] using hs
  refine ⟨∑' n, g n, PowerSeries.ext fun m => ?_⟩
  let φ : TateDisk K r →+ K :=
    (PowerSeries.coeff K m).toAddMonoidHom.comp (taylor r).toAddMonoidHom
  have hCont : Continuous φ := (PowerSeries.WithPiTopology.continuous_coeff K m).comp
    (continuous_taylor r)
  have hSum := (hNorm.of_norm.hasSum.map φ hCont).tsum_eq
  change φ (∑' n, g n) = PowerSeries.coeff K m f
  rw [← hSum, tsum_eq_single m]
  · change PowerSeries.coeff K m (taylor r
      (monomialInDisk r m (PowerSeries.coeff K m f))) = _
    unfold monomialInDisk
    rw [coeff_taylor_coe, coeff_monomial_same]
  · intro j hj
    change PowerSeries.coeff K m (taylor r
      (monomialInDisk r j (PowerSeries.coeff K j f))) = 0
    unfold monomialInDisk
    rw [coeff_taylor_coe, coeff_monomial_of_ne _ hj]

end EValuesFactorization.TateDisk
