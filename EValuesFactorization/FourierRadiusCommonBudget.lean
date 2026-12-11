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

/-- Strict and broad bounds for each member of a finite family imply the
same respective bound for the minimum of all its radii. -/
theorem fourierOrdinaryRadiusDefectBudget_of_finite_min {ι α : Type*}
    (places : ℕ → Finset ι) (family : Finset α) (π : ι → ℝ≥0)
    (r : α → ι → ℝ≥0∞) (hr : ∀ a ∈ family, ∀ v, 0 < r a v) :
    let b (a : α) (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (r a v)
    let bMin (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (family.inf fun a => r a v)
    ((∀ a ∈ family, ∃ C, ∀ N, b a N ≤ C) → ∃ C, ∀ N, bMin N ≤ C) ∧
    ((∀ a ∈ family, b a =o[atTop] fun n => Real.log (n : ℝ)) →
      bMin =o[atTop] fun n => Real.log (n : ℝ)) := by
  classical
  let b (a : α) (N : ℕ) := ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (r a v)
  let bMin (N : ℕ) :=
    ∑ v ∈ places N, fourierOrdinaryRadiusDefect (π v) (family.inf fun a => r a v)
  have hLocal (v : ι) (s : Finset α) (hs : ∀ a ∈ s, 0 < r a v) :
      fourierOrdinaryRadiusDefect (π v) (s.inf fun a => r a v) ≤
        ∑ a ∈ s, fourierOrdinaryRadiusDefect (π v) (r a v) := by
    induction s using Finset.induction_on with
    | empty => simp [fourierOrdinaryRadiusDefect, cappedFourierOrdinaryRadius]
    | @insert a s ha ih =>
      have hPos : 0 < s.inf (fun a => r a v) :=
        (Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun a hx =>
          hs a (Finset.mem_insert_of_mem hx)
      rw [Finset.inf_insert, Finset.sum_insert ha]
      exact (fourierOrdinaryRadiusDefect_min_le_add (π v)
        (hs a (Finset.mem_insert_self _ _)) hPos).trans
          (add_le_add_left (ih fun a hx => hs a (Finset.mem_insert_of_mem hx)) _)
  have hSum (N : ℕ) : bMin N ≤ ∑ a ∈ family, b a N := by
    unfold bMin b
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun v _ => hLocal v family (fun a ha => hr a ha v)
  constructor
  · intro h
    choose C hC using h
    refine ⟨∑ a ∈ family.attach, C a a.property, fun N => (hSum N).trans ?_⟩
    rw [← Finset.sum_attach family (fun a => b a N)]
    exact Finset.sum_le_sum fun a _ => hC a a.property N
  · intro h
    have hTotal : (fun N => ∑ a ∈ family, b a N) =o[atTop] fun n => Real.log (n : ℝ) :=
      Asymptotics.IsLittleO.sum h
    apply (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
    filter_upwards [Asymptotics.isLittleO_iff.mp hTotal hε] with N hN
    have hNonnegative : 0 ≤ bMin N := Finset.sum_nonneg fun v _ =>
      fourierOrdinaryRadiusDefect_nonneg (π v) ((Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun a ha =>
        hr a ha v)
    rw [Real.norm_of_nonneg hNonnegative]
    exact ((hSum N).trans (le_abs_self _)).trans hN

end EValuesFactorization
