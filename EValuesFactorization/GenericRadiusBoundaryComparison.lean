import EValuesFactorization.GenericConnectionConcavity
import EValuesFactorization.GenericDworkRobbaCost

/-! Interior radius comparisons pass to the outer Gauss point by concavity. -/

noncomputable section

open Filter Polynomial
open scoped Topology ENNReal NNReal

namespace EValuesFactorization

/-- The boundary value of a concave log-radius function lies below any
uniform bound on its normalized values along a sequence from the interior. -/
theorem mul_logRadius_at_zero_le_of_interior_comparison
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Iic 0) f)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hLeft : ∀ᶠ n in atTop, x n ≤ 0)
    {c b L : ℝ} (hc : 0 ≤ c) (hBound : ∀ᶠ n in atTop, c * (f (x n) - x n) + b * x n ≤ L) :
    c * f 0 ≤ L := by
  have hRight : ∀ᶠ n in atTop, -1 ≤ x n :=
    (hx.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).mono fun _ hn => le_of_lt hn
  let g (t : ℝ) := c * ((-t) * f (-1) + (1 + t) * f 0 - t) + b * t
  have hContinuous : Continuous g := by
    unfold g
    fun_prop
  have hLim : Tendsto (fun n => g (x n)) atTop (𝓝 (c * f 0)) := by
    simpa [g] using (hContinuous.continuousAt.tendsto.comp hx)
  apply le_of_tendsto hLim
  filter_upwards [hLeft, hRight, hBound] with n hn hn' hL
  have hLine := hf.2 (show -1 ∈ Set.Iic (0 : ℝ) by norm_num) (show (0 : ℝ) ∈ Set.Iic 0 by simp)
    (show 0 ≤ -x n by linarith) (show 0 ≤ 1 + x n by linarith)
    (show -x n + (1 + x n) = 1 by ring)
  change (-x n) * f (-1) + (1 + x n) * f 0 ≤ f ((-x n) * (-1) + (1 + x n) * 0) at hLine
  rw [show (-x n) * (-1) + (1 + x n) * 0 = x n by ring] at hLine
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hLine _) hc) _).trans hL

/-- A sequence of normalized interior radius bounds yields the same
logarithmic defect bound at the unit Gauss radius by concavity. -/
theorem ordinaryRadius_pos_and_log_defect_le_of_interior_comparison
    (R : ℝ → ℝ≥0∞) (ordinary : ℝ≥0∞) (d : ℕ)
    (hConcave : ConcaveOn ℝ (Set.Iic 0) (fun x => Real.log (R x).toReal))
    (hPos : ∀ y ≤ 0, 0 < R y) (hFinite : ∀ y ≤ 0, R y ≠ ⊤)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hLeft : ∀ᶠ n in atTop, x n ≤ 0)
    (hCompare : ∀ᶠ n in atTop, let ρ := ENNReal.ofReal (Real.exp (x n))
      (R (x n) / ρ) ^ d ≤ min ρ ordinary / ρ) :
    0 < min 1 ordinary ∧
      -Real.log (min 1 ordinary).toReal ≤ (d : ℝ) * (-Real.log (R 0).toReal) := by
  have hBound : ∀ᶠ n in atTop, 0 < (min 1 ordinary).toReal ∧
      (d : ℝ) * (Real.log (R (x n)).toReal - x n) + (1 : ℝ) * x n ≤
        Real.log (min 1 ordinary).toReal := by
    filter_upwards [hLeft, hCompare] with n hn hComparison
    let ρ := ENNReal.ofReal (Real.exp (x n))
    let G := R (x n)
    let O := min ρ ordinary
    have hρ₀ : 0 < ρ := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hρ₁ : ρ ≤ 1 := by
      change ENNReal.ofReal (Real.exp (x n)) ≤ 1
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr hn)
    have hρf : ρ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hO : O / ρ ≤ 1 := by
      rw [← ENNReal.div_self (ne_of_gt hρ₀) hρf]
      exact ENNReal.div_le_div_right (min_le_left _ _) _
    have hDen : ρ.toReal = Real.exp (x n) := ENNReal.toReal_ofReal (Real.exp_pos _).le
    have hG₀ : 0 < G.toReal := ENNReal.toReal_pos (ne_of_gt (hPos _ hn)) (hFinite _ hn)
    have hReal := ENNReal.toReal_mono (hO.trans_lt ENNReal.one_lt_top).ne
      (show (G / ρ) ^ d ≤ O / ρ from hComparison)
    rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_div, hDen] at hReal
    have hExp := Real.exp_pos (x n)
    have hOrd₀ : 0 < O.toReal :=
      (div_pos_iff_of_pos_right hExp).mp ((pow_pos (div_pos hG₀ hExp) _).trans_le hReal)
    have hLog := Real.log_le_log (pow_pos (div_pos hG₀ hExp) _) hReal
    rw [Real.log_pow, Real.log_div hG₀.ne' hExp.ne', Real.log_div hOrd₀.ne' hExp.ne',
      Real.log_exp] at hLog
    have hOrd : O.toReal ≤ (min 1 ordinary).toReal :=
      ENNReal.toReal_mono ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne (min_le_min hρ₁ le_rfl)
    have hLogOrd := Real.log_le_log hOrd₀ hOrd
    refine ⟨hOrd₀.trans_le hOrd, ?_⟩
    change (d : ℝ) * (Real.log G.toReal - x n) + (1 : ℝ) * x n ≤ _
    linarith
  obtain ⟨n, hn, _⟩ := hBound.exists
  refine ⟨(ENNReal.toReal_pos_iff.mp hn).1, ?_⟩
  have h := mul_logRadius_at_zero_le_of_interior_comparison hConcave hx hLeft (Nat.cast_nonneg d)
    (hBound.mono fun _ h => h.2)
  linarith

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {d : ℕ}

/-- Good clearing data give the concavity needed to transfer a regular
singular radius bound from interior disks to the unit Gauss point. -/
theorem ordinaryRadius_pos_and_log_defect_le_of_good_rational_clearing
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1) (ordinary : ℝ≥0∞)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hLeft : ∀ᶠ n in atTop, x n ≤ 0)
    (hCompare : ∀ᶠ n in atTop, let ρ := ENNReal.ofReal (Real.exp (x n))
      (gaussPointMatrixCappedRadius (T * X) U (x n) / ρ) ^ ((d + 1) * ((d + 1) * (d + 1))) ≤
        min ρ ordinary / ρ) :
    0 < min 1 ordinary ∧ -Real.log (min 1 ordinary).toReal ≤
      (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) *
        (-Real.log (gaussPointMatrixCappedRadius (T * X) U 0).toReal) := by
  let D := T * X
  have hCoeff : D.coeff 1 = T.coeff 0 := Polynomial.coeff_mul_X T 0
  have hCoeffNorm : ‖D.coeff 1‖₊ = 1 := hCoeff ▸ hT₀
  have hMem : 1 ∈ D.support := Polynomial.mem_support_iff.mpr (by
    intro h
    simp [h] at hCoeffNorm)
  have hD : D ≠ 0 := fun h => by simp [h] at hMem
  have hIndex : ∀ n ∈ D.support, 1 ≤ n := by
    intro n hn
    by_contra! h
    have hn₀ : n = 0 := by omega
    exact (Polynomial.mem_support_iff.mp hn) (hn₀ ▸ Polynomial.coeff_mul_X_zero T)
  have hGauss : gaussNNNorm 1 D = 1 := by
    apply le_antisymm _ (by simpa only [one_pow, mul_one, hCoeffNorm] using gaussNNNorm_coeff_le 1 D 1)
    apply Finset.sup_le
    intro n _
    change ‖D.coeff n‖₊ * (1 : ℝ≥0) ^ n ≤ 1
    rw [one_pow, mul_one]
    cases n with
    | zero => simp [D]
    | succ n => rw [show D.coeff (n + 1) = T.coeff n from Polynomial.coeff_mul_X T n]; exact hT n
  have hDom : logGaussNorm D 0 = Real.log ‖D.coeff 1‖ + (1 : ℕ) * (0 : ℝ) := by
    have hNorm : ‖D.coeff 1‖ = 1 := congrArg NNReal.toReal hCoeffNorm
    simp [logGaussNorm, hGauss, hNorm]
  have hConcave := concaveOn_log_gaussPointMatrixCappedRadius p (Nat.succ_pos d) D hD U 1 0
    hMem hIndex hDom
  have hR (y : ℝ) : 0 < (gaussPointMatrixCappedRadius D U y).toReal :=
    gaussPointMatrixCappedRadius_toReal_pos_padic p D hD U y
  exact ordinaryRadius_pos_and_log_defect_le_of_interior_comparison (gaussPointMatrixCappedRadius D U)
    ordinary _ hConcave (fun y _ => (ENNReal.toReal_pos_iff.mp (hR y)).1)
    (fun y _ => (ENNReal.toReal_pos_iff.mp (hR y)).2.ne) hx hLeft hCompare

end EValuesFactorization
