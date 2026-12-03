import EValuesFactorization.InverseFourierLogBlockRadius
import EValuesFactorization.NumberFieldRationalLaurentProductRadius
import EValuesFactorization.FourierFrameCoefficientDenominators
import EValuesFactorization.PowerSeriesDownsamplingRadius
import EValuesFactorization.FourierRadiusDefectBudget

/-! Recovering the source radius from the normalized rational Fourier frame. -/

noncomputable section

open HahnSeries LaurentPolynomial NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "PS" => PowerSeries K

private theorem exists_le_radius_of_fourierFrameRow (ρ : ι → F)
    (L : Matrix ι ι (LaurentPolynomial K)) (C : Matrix ι ι K) (j : ι) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad, ∀ (Z : Matrix ι ι PS) (R : ℝ≥0∞), R ≤ 1 →
      (∀ a b, R ≤ powerSeriesRadius (PowerSeries.map (finitePlacePadicEmbedding v) (Z a b))) →
      let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
      R ≤ powerSeriesRadius (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v)
        (∑ i, ordinaryLaurentExpansion (ρ i) * (V * C.map (algebraMap K S)) i j)) 0) := by
  obtain ⟨bad, hBad⟩ := exists_le_radius_of_sum_rationalLaurentProducts
    (fun a : ι × (ι × ι) =>
      ρ a.1 * rationalEvalFiniteLaurent (L a.1 a.2.2) * algebraMap K F (C a.2.1 j))
  refine ⟨bad, fun v hv Z R hR hZ => ?_⟩
  dsimp only
  rw [fourierFrameRow_eq_sum_rationalLaurentProducts ρ L Z C j]
  exact hBad v hv (fun a => Z a.2.2 a.2.1) R hR (fun a => hZ a.2.2 a.2.1)

/-- A lower radius bound for the normalized Fourier entries gives the
original source log radii by downsampling and inverse Laplace mixing. -/
theorem exists_le_radius_source_of_fourierFrame
    (ρ : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (C : ℕ → Matrix ι ι K) (j : ι) {n : ℕ} (hn : 0 < n) (m : ℤ)
    (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (haK : ∀ z : ℤ, (a : K) ≠ (z : K))
    (s : LaurentSeries (Polynomial K)) (d : ℕ) (hDegree : ∀ k : ℕ, (s.coeff k).natDegree ≤ d)
    (hCoeff : ∀ k t : ℕ,
      ((fourierLogBlockEquiv (a : K) haK s).coeff (k : ℤ)).coeff t =
        (∑ i, ordinaryLaurentExpansion (ρ i) *
          ((laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z) *
            (C t).map (algebraMap K S)) i j).coeff ((n : ℤ) * (k : ℤ) + m)) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad, ¬ finitePlaceRationalPrime v ∣ a.den →
      ∀ R : ℝ≥0∞, R ≤ 1 →
      (∀ i l, R ≤ powerSeriesRadius (PowerSeries.map (finitePlacePadicEmbedding v) (Z i l))) →
      ∀ t, (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ≥0∞) * R ^ n ≤
        powerSeriesRadius (PowerSeries.mk fun k => finitePlacePadicEmbedding v ((s.coeff (k : ℤ)).coeff t)) := by
  classical
  choose bad hBad using fun t : Fin (d + 1) => exists_le_radius_of_fourierFrameRow ρ L (C t) j
  refine ⟨Finset.univ.biUnion bad, fun v hv hDen R hR hZ => ?_⟩
  let p := finitePlaceRationalPrime v
  letI : Fact p.Prime := ⟨finitePlaceRationalPrime_prime v⟩
  let E := FinitePlacePadicCompletion v
  let φ := finitePlacePadicEmbedding v
  have haE (z : ℤ) : (a : E) ≠ (z : E) := fun h => ha z (by exact_mod_cast h)
  let sE := logCoefficientFieldMap φ s
  let u := fourierLogBlockEquiv (a : K) haK s
  let uE := fourierLogBlockEquiv (a : E) haE sE
  have hMap : logCoefficientFieldMap φ u = uE := by
    simpa only [u, uE, sE, map_ratCast] using fourierLogBlockEquiv_field_map φ (a : K) haK
      (fun z => by simpa only [map_ratCast] using haE z) s
  have hU (k : ℤ) (t : ℕ) : (uE.coeff k).coeff t = φ ((u.coeff k).coeff t) := by
    rw [← hMap]
    change ((u.coeff k).map φ).coeff t = _
    exact Polynomial.coeff_map _ _
  have hSE (k : ℤ) (t : ℕ) : (sE.coeff k).coeff t = φ ((s.coeff k).coeff t) := by
    change ((s.coeff k).map φ).coeff t = _
    exact Polynomial.coeff_map _ _
  have hDegreeE (k : ℕ) : (sE.coeff k).natDegree ≤ d := by
    change ((s.coeff (k : ℤ)).map φ).natDegree ≤ d
    exact Polynomial.natDegree_map_le.trans (hDegree k)
  have hInput (t : ℕ) (ht : t ≤ d) : R ^ n ≤ powerSeriesRadius (PowerSeries.mk fun k =>
      (uE.coeff ((k : ℤ) + 1)).coeff t) := by
    let b : Fin (d + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
    let g := laurentSeriesMap φ (∑ i, ordinaryLaurentExpansion (ρ i) *
      (V * (C t).map (algebraMap K S)) i j)
    have hb : v ∉ bad b := fun h => hv (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h⟩)
    have hGr : R ≤ powerSeriesRadius (laurentPowerTail g ((n : ℤ) + m)) :=
      (hBad b v hb Z R hR hZ).trans_eq (powerSeriesRadius_laurentPowerTail g 0 _)
    have hDown : downsamplePowerSeries n (laurentPowerTail g ((n : ℤ) + m)) =
        PowerSeries.mk (fun k => (uE.coeff ((k : ℤ) + 1)).coeff t) := by
      apply PowerSeries.ext
      intro k
      simp only [coeff_downsamplePowerSeries, laurentPowerTail, PowerSeries.coeff_mk, hU]
      calc
        _ = φ ((∑ i, ordinaryLaurentExpansion (ρ i) * (V * (C t).map (algebraMap K S)) i j).coeff
            ((n : ℤ) * ((k + 1 : ℕ) : ℤ) + m)) := by
          dsimp only [g]
          rw [laurentSeriesMap_coeff]
          congr 2
          push_cast
          ring
        _ = _ := congrArg φ (by simpa only [Nat.cast_add, Nat.cast_one, u] using (hCoeff (k + 1) t).symm)
    rw [← hDown]
    exact (pow_le_pow_left₀ (zero_le _) hGr n).trans (powerSeriesRadius_pow_le_downsample hn _)
  intro t
  have hResult := le_radius_source_of_fourierLogBlockEquiv p a ha haE hDen sE d hDegreeE (R ^ n) hInput t
  simpa only [hSE] using hResult

/-- Downsampling multiplies the capped logarithmic radius defect by at
most its degree when the source radius has the corresponding lower bound. -/
theorem fourierOrdinaryRadiusDefect_le_of_radius_pow {π : ℝ≥0} (hπ : 0 < π)
    {R r : ℝ≥0∞} (hR : 0 < R) (hR₁ : R ≤ 1) (n : ℕ)
    (hBound : (π : ℝ≥0∞) * R ^ n ≤ r) :
    fourierOrdinaryRadiusDefect π r ≤ (n : ℝ) * radiusDefect 1 R.toReal := by
  have hCap : R ^ n ≤ cappedFourierOrdinaryRadius π r := by
    refine le_min (pow_le_one₀ (zero_le _) hR₁) ?_
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hπ.ne'))
      (Or.inl ENNReal.coe_ne_top)).mpr (by simpa only [mul_comm] using hBound)
  have hRfin : R ≠ ⊤ := (hR₁.trans_lt ENNReal.one_lt_top).ne
  have hCapfin : cappedFourierOrdinaryRadius π r ≠ ⊤ :=
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hRpos : 0 < R.toReal := ENNReal.toReal_pos hR.ne' hRfin
  have hRtoReal₁ : R.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hR₁
  have hCapReal := ENNReal.toReal_mono hCapfin hCap
  rw [ENNReal.toReal_pow] at hCapReal
  have hCappos := (pow_pos hRpos n).trans_le hCapReal
  calc
    _ ≤ Real.log (1 / R.toReal ^ n) := Real.log_le_log (div_pos one_pos hCappos)
      (div_le_div_of_nonneg_left zero_le_one (pow_pos hRpos n) hCapReal)
    _ = _ := by
      rw [one_div, Real.log_inv, Real.log_pow, radiusDefect, one_div, Real.log_inv,
        max_eq_right (neg_nonneg.mpr (Real.log_nonpos hRpos.le hRtoReal₁))]
      ring

end EValuesFactorization
