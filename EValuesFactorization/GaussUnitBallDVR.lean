import EValuesFactorization.CompletedGaussDerivative
import EValuesFactorization.NormUnitBallDVR
import EValuesFactorization.TateUnitBallReduction

/-! The completed unit Gauss field has the coefficient value group. -/

noncomputable section

open scoped NNReal Polynomial

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance : Fact (0 < (1 : ℝ≥0)) := ⟨zero_lt_one⟩

private theorem exists_norm_eq_coeffField_gaussRational (f : GaussRationalField K zero_lt_one) :
    ∃ c : K, ‖c‖ = ‖f‖ := by
  let e (P : K[X]) : TateDisk K 1 := ↑(show GaussPolynomial K 1 from P)
  have hP (P : K[X]) : ∃ c : K, ‖c‖ = (gaussNNNorm 1 P : ℝ) := by
    have h : ‖e P‖ = (gaussNNNorm 1 P : ℝ) := by
      rw [show ‖e P‖ = ‖(show GaussPolynomial K 1 from P)‖ from UniformSpace.Completion.norm_coe _]
      rfl
    obtain ⟨c, hc⟩ := TateDisk.exists_norm_eq_coeffField (e P)
    exact ⟨c, hc.trans h⟩
  obtain ⟨A, B, _, hf⟩ := IsFractionRing.div_surjective (A := K[X]) (show RatFunc K from f)
  obtain ⟨a, ha⟩ := hP A
  obtain ⟨b, hb⟩ := hP B
  refine ⟨a / b, ?_⟩
  change ‖a / b‖ = (gaussRationalNNNorm zero_lt_one (show RatFunc K from f) : ℝ)
  rw [← hf, map_div₀, gaussRationalNNNorm_algebraMap, gaussRationalNNNorm_algebraMap,
    NNReal.coe_div, norm_div, ha, hb]

/-- Every norm in the completed Gauss field at radius one is attained by a
coefficient, since a sufficiently close rational approximation has the same norm. -/
theorem exists_norm_eq_coeffField_completedGauss (x : CompletedGaussField K zero_lt_one) :
    ∃ c : K, ‖c‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x (norm_pos_iff.mpr hx)
  rw [dist_eq_norm] at hy
  have hSmall : ‖(y : CompletedGaussField K zero_lt_one) + -x‖ <
      max ‖(y : CompletedGaussField K zero_lt_one)‖ ‖-x‖ := by
    rw [← sub_eq_add_neg, norm_neg]
    exact (by simpa only [norm_sub_rev] using hy : ‖(y : CompletedGaussField K zero_lt_one) - x‖ < ‖x‖).trans_le
      (le_max_right _ _)
  have hNorm := IsUltrametricDist.norm_eq_of_add_norm_lt_max hSmall
  rw [norm_neg, UniformSpace.Completion.norm_coe] at hNorm
  obtain ⟨c, hc⟩ := exists_norm_eq_coeffField_gaussRational y
  exact ⟨c, hc.trans hNorm⟩

/-- The completed unit Gauss field inherits the coefficient uniformizer
and its norm gap. -/
theorem exists_uniformizer_normGap_completedGauss_of_normGap (π : K) (hπ₀ : π ≠ 0)
    (hπ : ‖π‖ < 1) (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) :
    ∃ t : CompletedGaussField K zero_lt_one,
      t ≠ 0 ∧ ‖t‖ < 1 ∧ ∀ x : CompletedGaussField K zero_lt_one, ‖x‖ < 1 → ‖x‖ ≤ ‖t‖ := by
  let Φ := algebraMap K (CompletedGaussField K zero_lt_one)
  have hNorm : ‖Φ π‖ = ‖π‖ := norm_algebraMap_completedGaussField zero_lt_one π
  refine ⟨Φ π, (map_ne_zero Φ).mpr hπ₀, hNorm.trans_lt hπ, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := exists_norm_eq_coeffField_completedGauss x
  rw [← ha, hNorm]
  exact hGap a (ha.trans_lt hx)

/-- A coefficient uniformizer supplies a discrete valuation on the unit-ball
ring of the completed unit Gauss field. -/
theorem isDiscreteValuationRing_completedGauss_normUnitBall_of_normGap (π : K) (hπ₀ : π ≠ 0)
    (hπ : ‖π‖ < 1) (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) :
    IsDiscreteValuationRing (normUnitBall (CompletedGaussField K zero_lt_one)) := by
  obtain ⟨t, ht₀, ht, h⟩ := exists_uniformizer_normGap_completedGauss_of_normGap π hπ₀ hπ hGap
  exact isDiscreteValuationRing_normUnitBall_of_normGap t ht₀ ht h

/-- The unit Gauss field over a finite normed p-adic extension has a
discrete unit-ball ring. -/
theorem isDiscreteValuationRing_completedGauss_normUnitBall (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    IsDiscreteValuationRing (normUnitBall (CompletedGaussField K zero_lt_one)) := by
  obtain ⟨π, hπ₀, hπ, hGap⟩ := exists_uniformizer_normGap_of_finiteDimensional_padic p (K := K)
  exact isDiscreteValuationRing_completedGauss_normUnitBall_of_normGap π hπ₀ hπ hGap

end EValuesFactorization
