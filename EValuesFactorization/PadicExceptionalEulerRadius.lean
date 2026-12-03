import EValuesFactorization.ArchimedeanEulerCoefficientBounds
import EValuesFactorization.EulerCommutatorSpectrum
import EValuesFactorization.PadicDivisorRecurrenceAny
import EValuesFactorization.PowerSeriesRadiusRescale

/-! Positive radius at a fixed p-adic place with arbitrary rational exponents. -/

noncomputable section

open Finset Polynomial StrictEUnit
open scoped PowerSeries NNReal ENNReal

namespace EValuesFactorization

variable {K J : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype J] [DecidableEq J] [CharZero K]

set_option maxHeartbeats 1300000 in
/-- The centered Frobenius solution and the Euler coefficient matrix of a
rational regular-singular system have positive ordinary radius at any place
whose residue has rational spectrum. -/
theorem exists_positive_radii_of_cleared_rational_eulerReduction
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (U : Matrix J J K[X]) (hT₀ : T.coeff 0 ≠ 0)
    (Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∃ G : Matrix J J K⟦X⟧, 0 < matrixPowerSeriesRadius G ∧ 0 < matrixPowerSeriesRadius Y ∧
      Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M := by
  classical
  let G : Matrix J J K⟦X⟧ := fun i j => (T : K⟦X⟧)⁻¹ * (U i j : K⟦X⟧)
  have hT : PowerSeries.constantCoeff K (T : K⟦X⟧) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have hTG : (T : K⟦X⟧) • G = Polynomial.coeToPowerSeries.ringHom.mapMatrix U := by
    ext i j : 1
    change (T : K⟦X⟧) * ((T : K⟦X⟧)⁻¹ * (U i j : K⟦X⟧)) = _
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hT, one_mul]
    rfl
  have hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M := by
    apply eq_sub_of_add_eq
    rw [← hTG, Matrix.smul_mul] at hEq
    ext i j : 1
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hT)).mul_left_cancel
      (congrArg (fun A : Matrix J J K⟦X⟧ => A i j) hEq)
  obtain ⟨C, B, hB, hG⟩ := exists_polynomialQuotient_coeff_bound T U hT₀
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hRadG : ((B⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ matrixPowerSeriesRadius G := by
    refine le_iInf fun i => le_iInf fun j => ?_
    apply le_powerSeriesRadius_of_polynomial_exponential_bound _ (C : ℝ) hB₀ 0
    intro n
    simp only [pow_zero, mul_one]
    exact_mod_cast hG n i j
  refine ⟨G, (ENNReal.coe_pos.mpr (inv_pos.mpr hB₀)).trans_le hRadG, ?_, hY⟩
  let D := eulerCommutatorMatrix M
  obtain ⟨hSplitD, hDifference⟩ := eulerCommutatorMatrix_splits_and_root_differences M hSplit
  let roots := D.charpoly.roots.toList
  have hGet (k : Fin roots.length) : ∃ q : ℚ, (q : K) = roots.get k := by
    have hk : roots.get k ∈ D.charpoly.roots := Multiset.mem_toList.mp (List.get_mem roots k)
    obtain ⟨a, ha, b, hb, hab⟩ := hDifference _ hk
    obtain ⟨ra, hra⟩ := hRat a ha
    obtain ⟨rb, hrb⟩ := hRat b hb
    exact ⟨ra - rb, by rw [Rat.cast_sub, hra, hrb, hab]⟩
  choose a ha using hGet
  let s : Finset (Fin roots.length) := univ
  have hChar : D.charpoly = ∏ k ∈ s, (X - Polynomial.C ((a k : ℚ) : K)) := by
    simp only [s, ha]
    rw [← List.prod_ofFn]
    change D.charpoly = (List.ofFn (fun k : Fin roots.length => X - Polynomial.C roots[(k : ℕ)])).prod
    rw [List.ofFn_getElem_eq_map roots (fun x : K => X - Polynomial.C x)]
    rw [Polynomial.eq_prod_roots_of_monic_of_splits_id D.charpoly_monic hSplitD]
    conv_lhs => rw [← Multiset.coe_toList D.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  obtain ⟨π, hπ₀, hπ⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (NNReal.coe_pos.mpr hB₀)) hπ
  let c := π ^ l
  have hc : c ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hπ₀)
  have hcB : ‖c‖ * (B : ℝ) ≤ 1 := by
    rw [norm_pow]
    exact (le_div_iff₀ (NNReal.coe_pos.mpr hB₀)).mp (by simpa only [one_div] using hl.le)
  let f := PowerSeries.rescale c
  let V := f.mapMatrix Y
  let A := f.mapMatrix G
  have hEuler (x : K⟦X⟧) : f (powerSeriesEuler x) = powerSeriesEuler (f x) := by
    ext n
    simp only [f, PowerSeries.coeff_rescale, coeff_powerSeriesEuler]
    ring
  have hConst : f.mapMatrix ((PowerSeries.C K).mapMatrix M) = (PowerSeries.C K).mapMatrix M := by
    ext i j : 1
    change PowerSeries.rescale c (PowerSeries.C K (M i j)) = PowerSeries.C K (M i j)
    ext n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · subst n; simp
    · simp
  have hV : V.map powerSeriesEuler = A * V - V * (PowerSeries.C K).mapMatrix M := by
    have h := congrArg f.mapMatrix hY
    rw [map_sub, map_mul, map_mul, hConst] at h
    exact (Matrix.ext fun i j => hEuler (Y i j)).symm.trans h
  have hV₀ : V.map (PowerSeries.coeff K 0) = 1 := by
    ext i j : 1
    change PowerSeries.coeff K 0 (PowerSeries.rescale c (Y i j)) = _
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun A : Matrix J J K => A i j) hY₀
  let C₁ := max 1 C
  have hBound (n : ℕ) (i j : J) : ‖PowerSeries.coeff K n (A i j)‖ ≤ C₁ := by
    change ‖PowerSeries.coeff K n (PowerSeries.rescale c (G i j))‖ ≤ _
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow]
    calc
      _ ≤ ‖c‖ ^ n * ((C : ℝ) * (B : ℝ) ^ n) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hG n i j) (by positivity)
      _ = (C : ℝ) * (‖c‖ * (B : ℝ)) ^ n := by rw [mul_pow]; ring
      _ ≤ C := mul_le_of_le_one_right (NNReal.coe_nonneg _) (pow_le_one₀ (by positivity) hcB)
      _ ≤ C₁ := NNReal.coe_le_coe.mpr (le_max_right _ _)
  obtain ⟨b, hb, hNorm, hStep⟩ := exists_eulerReduction_prefix_bound p A V M C₁
    (le_max_left _ _) hBound hV hV₀ s a hChar
  have hPositive := matrixPowerSeriesRadius_pos_of_padicRationalDivisorRecurrence p s a V
    (C₁ ^ Fintype.card (J × J)) (one_le_pow₀ (le_max_left _ _)) b _ hb hNorm hStep
  rw [matrixPowerSeriesRadius_rescale hc] at hPositive
  by_cases hZero : matrixPowerSeriesRadius Y = 0
  · rw [hZero, ENNReal.zero_div] at hPositive
    exact (lt_irrefl _ hPositive).elim
  · exact pos_iff_ne_zero.mpr hZero

end EValuesFactorization
