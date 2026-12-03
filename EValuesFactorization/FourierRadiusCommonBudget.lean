import EValuesFactorization.FourierRadiusDefectBudget

/-! Combining the radius budgets of a frame and its dual. -/

noncomputable section

open Filter
open scoped Asymptotics NNReal ENNReal

namespace EValuesFactorization

private theorem fourierOrdinaryRadiusDefect_antitone (π : ℝ≥0) {r s : ℝ≥0∞}
    (hr : 0 < r) (hrs : r ≤ s) : fourierOrdinaryRadiusDefect π s ≤ fourierOrdinaryRadiusDefect π r := by
  have hCap (t : ℝ≥0∞) : cappedFourierOrdinaryRadius π t ≠ ⊤ :=
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hOrder : cappedFourierOrdinaryRadius π r ≤ cappedFourierOrdinaryRadius π s :=
    min_le_min le_rfl (ENNReal.div_le_div_right hrs _)
  have hPos : 0 < (cappedFourierOrdinaryRadius π r).toReal := ENNReal.toReal_pos
    (lt_min zero_lt_one (ENNReal.div_pos hr.ne' ENNReal.coe_ne_top)).ne' (hCap r)
  have hReal := ENNReal.toReal_mono (hCap s) hOrder
  exact Real.log_le_log (div_pos one_pos (hPos.trans_le hReal))
    (div_le_div_of_nonneg_left zero_le_one hPos hReal)

private theorem fourierOrdinaryRadiusDefect_min_le_add (π : ℝ≥0) {r s : ℝ≥0∞}
    (hr : 0 < r) (hs : 0 < s) :
    fourierOrdinaryRadiusDefect π (min r s) ≤
      fourierOrdinaryRadiusDefect π r + fourierOrdinaryRadiusDefect π s := by
  rcases le_total r s with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (fourierOrdinaryRadiusDefect_nonneg π hs)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (fourierOrdinaryRadiusDefect_nonneg π hr)

/-- Positive radius bounds for two frames give a common radius with both
strict and broad summation bounds. A finite exceptional set can be discarded. -/
theorem fourierOrdinaryRadiusDefectBudget_of_common_radius {ι : Type*} [DecidableEq ι]
    (places : ℕ → Finset ι) (bad : Finset ι) (π : ι → ℝ≥0)
    (r s : ι → ℝ≥0∞) (hr : ∀ v, 0 < r v) (hs : ∀ v, 0 < s v) :
    let bR (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (r v)
    let bS (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (s v)
    let bCommon (N : ℕ) := ∑ v ∈ (places N).filter (· ∉ bad), fourierOrdinaryRadiusDefect (π v) (min (r v) (s v))
    (((∃ C, ∀ N, bR N ≤ C) ∧ (∃ C, ∀ N, bS N ≤ C)) → ∃ C, ∀ N, bCommon N ≤ C) ∧
      (((bR =o[atTop] fun n => Real.log (n : ℝ)) ∧ (bS =o[atTop] fun n => Real.log (n : ℝ))) →
        bCommon =o[atTop] fun n => Real.log (n : ℝ)) := by
  let bR (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (r v)
  let bS (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (s v)
  let bCommon (N : ℕ) := ∑ v ∈ (places N).filter (· ∉ bad), fourierOrdinaryRadiusDefect (π v) (min (r v) (s v))
  have hSum (N : ℕ) : bCommon N ≤ bR N + bS N := by
    unfold bCommon bR bS
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun v _ => fourierOrdinaryRadiusDefect_min_le_add (π v) (hr v) (hs v)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => add_nonneg (fourierOrdinaryRadiusDefect_nonneg _ (hr v))
        (fourierOrdinaryRadiusDefect_nonneg _ (hs v)))
  constructor
  · rintro ⟨⟨B, hB⟩, ⟨C, hC⟩⟩
    exact ⟨B + C, fun N => (hSum N).trans (add_le_add (hB N) (hC N))⟩
  · rintro ⟨hR, hS⟩
    have hAdd : (fun N => bR N + bS N) =o[atTop] fun n => Real.log (n : ℝ) := hR.add hS
    apply (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
    filter_upwards [Asymptotics.isLittleO_iff.mp hAdd hε] with n hn
    have hNonneg : 0 ≤ bCommon n := Finset.sum_nonneg fun v _ =>
      fourierOrdinaryRadiusDefect_nonneg _ (lt_min (hr v) (hs v))
    rw [Real.norm_of_nonneg hNonneg]
    exact ((hSum n).trans (le_abs_self _)).trans hn

/-- Local radius improvement outside finitely many places transfers the
strict and broad defect budgets to the lifted frame. -/
theorem fourierOrdinaryRadiusDefectBudget_of_le_radius {ι : Type*} [DecidableEq ι]
    (places : ℕ → Finset ι) (bad : Finset ι) (π : ι → ℝ≥0)
    (r s : ι → ℝ≥0∞) (hr : ∀ v, 0 < r v) (hs : ∀ v, 0 < s v)
    (h : ∀ v ∉ bad, r v ≤ s v) :
    let bR (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (r v)
    let bS (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (s v)
    ((∃ C, ∀ N, bR N ≤ C) → ∃ C, ∀ N, bS N ≤ C) ∧
      ((bR =o[atTop] fun n => Real.log (n : ℝ)) → bS =o[atTop] fun n => Real.log (n : ℝ)) := by
  have hCompare (v : ι) (hv : v ∉ bad) :
      fourierOrdinaryRadiusDefect (π v) (s v) ≤ 1 * fourierOrdinaryRadiusDefect (π v) (r v) := by
    rw [one_mul]
    exact fourierOrdinaryRadiusDefect_antitone _ (hr v) (h v hv)
  exact ⟨bounded_defectBudget_of_comparison bad _ _ 1 zero_le_one
      (fun v => fourierOrdinaryRadiusDefect_nonneg _ (hr v))
      (fun v => fourierOrdinaryRadiusDefect_nonneg _ (hs v)) hCompare places,
    littleO_defectBudget_of_comparison bad _ _ 1 zero_le_one
      (fun v => fourierOrdinaryRadiusDefect_nonneg _ (hr v))
      (fun v => fourierOrdinaryRadiusDefect_nonneg _ (hs v)) hCompare places⟩

end EValuesFactorization
