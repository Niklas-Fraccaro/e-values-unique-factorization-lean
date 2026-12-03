import EValuesFactorization.GenericConnectionPrefixRadius
import EValuesFactorization.NumberFieldBombieriGalochkin
import EValuesFactorization.PadicFactorialPrefixCorrection

/-! A common denominator of an actual connection prefix bounds its local radius defect. -/

noncomputable section

open NumberField Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

private abbrev unitPos : (0 : ℝ≥0) < 1 := zero_lt_one

/-- At a place where the clearing has Gauss norm one, a common integral
denominator for the finite prefix bounds the full generic defect. -/
theorem mul_numberFieldConnectionDefect_le_of_prefixDenominator
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) (v : FinitePlace K)
    (hTv : gaussNNNorm 1 (finitePlacePolynomial v T) = 1)
    {N D : ℕ} (hPN : finitePlaceRationalPrime v ≤ N) (hD : 0 < D)
    (hIntegral : ∀ n ≤ N, ∀ i j k, IsIntegral ℤ
      ((D : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)) :
    (N : ℝ) * numberFieldConnectionDefect T U v ≤
      (D.factorization (finitePlaceRationalPrime v) : ℝ) * Real.log (finitePlaceRationalPrime v : ℝ) +
        2 * dworkRobbaPrimeLogCorrection (finitePlaceRationalPrime v) N := by
  let p := finitePlaceRationalPrime v
  letI : Fact p.Prime := ⟨finitePlaceRationalPrime_prime v⟩
  have hp : p.Prime := Fact.out
  have hN : 0 < N := hp.pos.trans_le hPN
  let L := FinitePlacePadicCompletion v
  let t := finitePlacePolynomial v T
  let u := finitePlacePolynomialMatrix v U
  have ht : t ≠ 0 := Polynomial.map_ne_zero hT
  let H : ℝ≥0 := ‖(D : ℚ_[p])‖₊⁻¹
  have hDnorm : 0 < ‖(D : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hD.ne')
  have hDnormNN : 0 < ‖(D : ℚ_[p])‖₊ := hDnorm
  have hH : 1 ≤ H := by
    exact one_le_inv_iff₀.mpr ⟨hDnormNN, IsUltrametricDist.nnnorm_natCast_le_one ℚ_[p] D⟩
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hNormCast : ‖(D : L)‖₊ = ‖(D : ℚ_[p])‖₊ := by
    apply NNReal.coe_injective
    change ‖(D : L)‖ = ‖(D : ℚ_[p])‖
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
  have hEmbed (P : L[X]) : ‖completedGaussEmbed unitPos (algebraMap L[X] (RatFunc L) P)‖₊ =
      gaussNNNorm 1 P := by
    change ‖(↑(show GaussRationalField L unitPos from algebraMap L[X] (RatFunc L) P) :
      CompletedGaussField L unitPos)‖₊ = _
    rw [UniformSpace.Completion.nnnorm_coe]
    exact gaussRationalNNNorm_algebraMap unitPos P
  have hPrefix (n : ℕ) (hn : n ≤ N) (i j : Fin r) :
      ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix unitPos t u i j)‖₊ ≤ H := by
    let P := dividedPolynomialConnectionSequence t u n i j
    have hP (k : ℕ) : ‖(D : L) * P.coeff k‖₊ ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      have h := (norm_finitePlacePadicEmbedding_le_one_iff v _).mpr
        ((isIntegral_iff_finitePlace_le_one _).mp (hIntegral n hn i j k) v)
      rw [map_mul, map_natCast, ← Polynomial.coeff_map, dividedPolynomialConnectionSequence_mapCoeff] at h
      exact h
    have hScaled : gaussNNNorm 1 (C (D : L) * P) ≤ 1 := by
      apply Finset.sup_le
      intro k _
      rw [coeff_C_mul, one_pow, mul_one]
      exact hP k
    rw [gaussNNNorm_mul unitPos, gaussNNNorm_C, hNormCast, mul_comm] at hScaled
    have hBound : gaussNNNorm 1 P ≤ H := by
      simpa only [H, one_mul] using (le_mul_inv_iff₀ hDnormNN).mpr hScaled
    rw [coeff_gaussPointFundamentalMatrix unitPos t ht u]
    simp only [map_div₀, map_pow, nnnorm_div, nnnorm_pow]
    have htNorm : gaussNNNorm 1 t = 1 := hTv
    rw [hEmbed P, hEmbed t, htNorm, one_pow, div_one]
    exact hBound
  let α : ℝ≥0 := padicFactorialRadius p * ((H * ‖(N.factorial : ℚ_[p])‖₊) ^ (1 / (N : ℝ)))⁻¹
  have hα : 0 < α := mul_pos (padicFactorialRadius_pos p)
    (inv_pos.mpr (NNReal.rpow_pos (mul_pos hHpos (show 0 < ‖(N.factorial : ℚ_[p])‖ from
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr N.factorial_ne_zero)))))
  have hRadius := le_gaussPointMatrixCappedRadius_of_prefix p t ht u hN hHpos hPrefix
  change min 1 (α : ℝ≥0∞) ≤ gaussPointMatrixCappedRadius t u 0 at hRadius
  have hFin : gaussPointMatrixCappedRadius t u 0 ≠ ⊤ := by
    apply ne_of_lt
    exact (min_le_left _ _).trans_lt ENNReal.ofReal_lt_top
  have hRadiusReal := ENNReal.toReal_mono hFin hRadius
  rw [ENNReal.toReal_min ENNReal.one_ne_top ENNReal.coe_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal] at hRadiusReal
  have hDefect := radiusDefect_antitone one_pos (lt_min one_pos (by exact_mod_cast hα)) hRadiusReal
  have hBound := mul_radiusDefect_le_of_padicFactorialPrefix p hPN hH
  have hLog : Real.log (H : ℝ) = (D.factorization p : ℝ) * Real.log (p : ℝ) := by
    simp only [H, NNReal.coe_inv, coe_nnnorm, Real.log_inv, Nat.factorization_def D hp]
    exact neg_log_norm_natCast_padic p hD
  rw [hLog] at hBound
  exact (mul_le_mul_of_nonneg_left hDefect (Nat.cast_nonneg N)).trans hBound

end EValuesFactorization
