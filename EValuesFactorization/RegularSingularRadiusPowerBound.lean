import EValuesFactorization.SolubleTateEulerReduction

/-! A rank-dependent lower comparison for ordinary and generic radii. -/

noncomputable section

open EValuesFactorization.TateDisk
open scoped NNReal ENNReal

namespace EValuesFactorization

/-- Below the factorial threshold, the loss from the companion coefficient
bound can be absorbed in a power whose exponent depends only on the rank. -/
theorem radius_pow_le_factorial_div_companionBound_pow {R ω : ℝ≥0}
    (hR : 0 < R) (hRω : R ≤ ω) (hω : ω ≤ 1) (d : ℕ) :
    R ^ ((d + 1) * ((d + 1) * (d + 1))) ≤
      (ω / max 1 ((ω / R) ^ (d + 1))) ^ ((d + 1) * (d + 1)) := by
  have hRatio : 1 ≤ ω / R := (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hRω)
  have hPow : 1 ≤ (ω / R) ^ (d + 1) := one_le_pow₀ hRatio
  rw [max_eq_right hPow, pow_mul]
  apply pow_le_pow_left' _ _
  apply (le_div_iff₀ (zero_lt_one.trans_le hPow)).mpr
  rw [← mul_pow, mul_div_cancel₀ _ hR.ne', pow_succ]
  exact mul_le_of_le_one_left (zero_le _) (pow_le_one₀ (zero_le ω) hω)

variable {K k : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fact (0 < (1 : ℝ≥0))] [Field k]
  (red : normUnitBall K →+* k) (hSurj : Function.Surjective red)
  (hKernel : ∀ a : normUnitBall K, red a = 0 ↔ ‖(a : K)‖ < 1)
  (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1)
  (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K]

include hSurj hKernel hπ₀ hπ hGap in
set_option maxHeartbeats 2400000 in
/-- The unit Gauss radius raised to the cube of the rank bounds the
centered radius from below in the range of visible radii. -/
theorem capped_genericRadius_pow_le_capped_reductionRadius_of_le_factorial {d : ℕ}
    (S : IntegralTateEulerSystem (K := K) p (d + 1))
    (hRat : S.HasRationalResidue p)
    (hSmall : unitDiskAnalyticEulerCappedRadius S.coefficient 0 ≤ (padicFactorialRadius p : ℝ≥0∞)) :
    (unitDiskAnalyticEulerCappedRadius S.coefficient 0) ^ ((d + 1) * ((d + 1) * (d + 1))) ≤
      min 1 (matrixPowerSeriesRadius S.reduction) := by
  let R := unitDiskAnalyticEulerCappedRadius S.coefficient 0
  let ω := padicFactorialRadius p
  let c : ℝ≥0 := max 1 ((ω / R.toNNReal) ^ (d + 1))
  have hc : 1 ≤ c := le_max_left _ _
  have hTop : R ≠ ⊤ := ((show R ≤ (ω : ℝ≥0∞) from hSmall).trans_lt ENNReal.coe_lt_top).ne
  let r := unitDiskGaussRadius 0
  let hr := unitDiskGaussRadius_pos 0
  letI : Fact (0 < r) := ⟨hr⟩
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  let hs := unitDiskGaussRadius_le_one 0
  obtain ⟨B, H, hH, hR, hB⟩ := exists_Euler_meromorphicGauge_rankBound p S.coefficient
  have hR₀ : 0 < R.toNNReal := ENNReal.toNNReal_pos (ne_of_gt hR) hTop
  have hRω : R.toNNReal ≤ ω := ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal hTop])
  obtain ⟨F, Y, M, hF, hY₀, hY, hM, hOrd⟩ :=
    exists_normalized_bounded_reduction_of_meromorphic_gauge red hSurj hKernel π hπ₀ hπ hGap p
      hs (by simp [r, unitDiskGaussRadius]) ht S B H hH (by exact_mod_cast hc) hB
  have hYBound := factorial_pow_div_le_matrixPowerSeriesRadius_of_bounded_tateEuler
    p F Y M c hc hF hY hY₀ (hM.symm ▸ S.residue_splits) (hM.symm ▸ hRat) (hM.symm ▸ S.residue_integral)
  have hc₀ : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  have hNum := radius_pow_le_factorial_div_companionBound_pow hR₀ hRω (padicFactorialRadius_lt_one p).le d
  change R.toNNReal ^ ((d + 1) * ((d + 1) * (d + 1))) ≤ (ω / c) ^ ((d + 1) * (d + 1)) at hNum
  rw [div_pow] at hNum
  have hPower := ENNReal.coe_le_coe.mpr hNum
  simp only [ENNReal.coe_div (pow_ne_zero _ hc₀), ENNReal.coe_pow, ENNReal.coe_toNNReal hTop] at hPower
  have hOne : R ≤ 1 := hSmall.trans (by exact_mod_cast (padicFactorialRadius_lt_one p).le)
  rw [← hOrd]
  refine le_min (pow_le_one₀ (zero_le _) hOne) ?_
  exact hPower.trans (by simpa only [ω, Fintype.card_fin] using hYBound)

set_option maxHeartbeats 2400000 in
/-- The two-sided radius transfer needs a constant depending only on the
rank. The cube exponent gives the required lower bound at every unit Gauss
radius for the normalized regular-singular reduction. -/
theorem capped_genericRadius_pow_le_capped_reductionRadius_finiteDimensional
    [FiniteDimensional ℚ_[p] K] {d : ℕ} (S : IntegralTateEulerSystem (K := K) p (d + 1))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hRat : S.HasRationalResidue p) :
    (unitDiskAnalyticEulerCappedRadius S.coefficient 0) ^ ((d + 1) * ((d + 1) * (d + 1))) ≤
      min 1 (matrixPowerSeriesRadius S.reduction) := by
  obtain ⟨π, hπ₀, hπ, hGap⟩ := exists_uniformizer_normGap_of_finiteDimensional_padic p (K := K)
  let hr : (0 : ℝ≥0) < 1 := Fact.out
  let F := CompletedGaussField K hr
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  letI : NormedAlgebra ℚ_[p] F := completedGaussPadicNormedAlgebra p hr
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  have hCanon := unitDiskAnalyticEulerCappedRadius_eq_unitGauss ht S.coefficient
  obtain ⟨_, _, _, hPos, _⟩ := exists_Euler_meromorphicGauge_rankBound p S.coefficient
  rcases lt_or_eq_of_le (hCanon.trans_le (min_le_left _ _)) with hBelow | hSoluble
  · rw [hCanon] at hPos hBelow ⊢
    refine capped_genericRadius_pow_le_capped_reductionRadius_of_terminal_bound p S hζ ht
      hRat hPos hBelow _ fun T u hu hTRat _ hSmall => ?_
    rw [← unitDiskAnalyticEulerCappedRadius_eq_unitGauss hu] at hSmall ⊢
    exact capped_genericRadius_pow_le_capped_reductionRadius_of_le_factorial (normResidueMap K)
      normResidueMap_surjective normResidueMap_eq_zero_iff π hπ₀ hπ hGap p T hTRat hSmall
  · rw [hSoluble, one_pow, capped_reductionRadius_eq_one_of_soluble_finiteDimensional p S hζ hRat hSoluble]

/-- The centered logarithmic defect is at most the cube of the rank times
the logarithmic unit Gauss defect. -/
theorem log_reductionRadius_defect_le_rankCube_mul_generic_defect
    [FiniteDimensional ℚ_[p] K] {d : ℕ} (S : IntegralTateEulerSystem (K := K) p (d + 1))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hRat : S.HasRationalResidue p) :
    -Real.log (min 1 (matrixPowerSeriesRadius S.reduction)).toReal ≤
      (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) *
        (-Real.log (unitDiskAnalyticEulerCappedRadius S.coefficient 0).toReal) := by
  have h := capped_genericRadius_pow_le_capped_reductionRadius_finiteDimensional p S hζ hRat
  obtain ⟨_, _, _, hPos, _⟩ := exists_Euler_meromorphicGauge_rankBound p S.coefficient
  let R := unitDiskAnalyticEulerCappedRadius S.coefficient 0
  have hR : R ≤ 1 := by
    change min (unitDiskGaussRadius 0 : ℝ≥0∞) _ ≤ 1
    exact (min_le_left _ _).trans (by exact_mod_cast unitDiskGaussRadius_le_one 0)
  have hR₀ : 0 < R.toReal :=
    ENNReal.toReal_pos (ne_of_gt hPos) (hR.trans_lt ENNReal.one_lt_top).ne
  have hDef := ENNReal.toReal_mono ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne h
  rw [ENNReal.toReal_pow] at hDef
  have hLog := Real.log_le_log (pow_pos hR₀ _) hDef
  rw [Real.log_pow] at hLog
  linarith

end EValuesFactorization
