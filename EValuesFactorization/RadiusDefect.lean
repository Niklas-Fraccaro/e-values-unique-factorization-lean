import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Positivity

/-! Finite exceptions and uniform radius comparisons preserve the arithmetic
defect bounds used in the Fourier transfer and the tame lift. -/

namespace EValuesFactorization

open Filter
open scoped Asymptotics

noncomputable section

/-- The nonnegative defect of an ordinary radius relative to its reference radius. -/
def radiusDefect (π r : ℝ) : ℝ := max 0 (Real.log (π / r))

theorem radiusDefect_nonneg (π r : ℝ) : 0 ≤ radiusDefect π r := le_max_left _ _

/-- Improving the ordinary radius decreases its arithmetic defect. -/
theorem radiusDefect_antitone {π r s : ℝ} (hπ : 0 < π) (hr : 0 < r) (hrs : r ≤ s) :
    radiusDefect π s ≤ radiusDefect π r := by
  have hs : 0 < s := hr.trans_le hrs
  exact max_le_max_left _ (Real.log_le_log (div_pos hπ hs) (div_le_div_of_nonneg_left hπ.le hr hrs))

variable {ι : Type*} [DecidableEq ι]
  (exceptional : Finset ι) (a b : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
  (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
  (h : ∀ i ∉ exceptional, b i ≤ C * a i)

include hC ha hb h in
/-- A uniform defect estimate off a finite set gives a sum estimate with one constant error. -/
theorem sum_defects_le_of_finite_exception (s : Finset ι) :
    (∑ i ∈ s, b i) ≤ C * (∑ i ∈ s, a i) + ∑ i ∈ exceptional, b i := by
  have hpoint (i : ι) (_ : i ∈ s) :
      b i ≤ C * a i + if i ∈ exceptional then b i else 0 := by
    by_cases hi : i ∈ exceptional
    · rw [if_pos hi]
      exact le_add_of_nonneg_left (mul_nonneg hC (ha i))
    · rw [if_neg hi, add_zero]
      exact h i hi
  calc
    (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (C * a i + if i ∈ exceptional then b i else 0) :=
      Finset.sum_le_sum hpoint
    _ = C * (∑ i ∈ s, a i) + ∑ i ∈ s.filter (· ∈ exceptional), b i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    _ ≤ C * (∑ i ∈ s, a i) + ∑ i ∈ exceptional, b i :=
      add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => (Finset.mem_filter.mp hi).2) (fun i _ _ => hb i)) _

variable (places : ℕ → Finset ι)

include hC ha hb h in
/-- A bounded strict defect budget is preserved under the uniform estimate. -/
theorem bounded_defectBudget_of_comparison
    (hbound : ∃ M : ℝ, ∀ N, (∑ i ∈ places N, a i) ≤ M) :
    ∃ M : ℝ, ∀ N, (∑ i ∈ places N, b i) ≤ M := by
  obtain ⟨M, hM⟩ := hbound
  refine ⟨C * M + ∑ i ∈ exceptional, b i, fun N => ?_⟩
  exact (sum_defects_le_of_finite_exception exceptional a b C hC ha hb h (places N)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hM N) hC) _)

include hC ha hb h in
/-- An `o(log N)` broad defect budget is preserved under the uniform estimate. -/
theorem littleO_defectBudget_of_comparison
    (hsmall : (fun N => ∑ i ∈ places N, a i) =o[atTop] fun N => Real.log (N : ℝ)) :
    (fun N => ∑ i ∈ places N, b i) =o[atTop] fun N => Real.log (N : ℝ) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmul : C * δ ≤ ε / 2 := by
    calc
      C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 2 := by
        have hC1 : C + 1 ≠ 0 := ne_of_gt (by positivity)
        dsimp [δ]
        field_simp [hC1]
        ring
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop, (∑ i ∈ exceptional, b i) ≤ (ε / 2) * Real.log (N : ℝ) :=
    (tendsto_atTop.1 (hlog.const_mul_atTop (by positivity : 0 < ε / 2))) _
  filter_upwards [Asymptotics.isLittleO_iff.mp hsmall hδ,
    (tendsto_atTop.1 hlog) 0, hevent] with N hsmallN hlogN hconst
  have hnonA : 0 ≤ ∑ i ∈ places N, a i := Finset.sum_nonneg fun i _ => ha i
  have hnonB : 0 ≤ ∑ i ∈ places N, b i := Finset.sum_nonneg fun i _ => hb i
  rw [Real.norm_of_nonneg hnonA, Real.norm_of_nonneg hlogN] at hsmallN
  rw [Real.norm_of_nonneg hnonB, Real.norm_of_nonneg hlogN]
  calc
    (∑ i ∈ places N, b i) ≤ C * (∑ i ∈ places N, a i) + ∑ i ∈ exceptional, b i :=
      sum_defects_le_of_finite_exception exceptional a b C hC ha hb h (places N)
    _ ≤ C * (δ * Real.log (N : ℝ)) + (ε / 2) * Real.log (N : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hsmallN hC) hconst
    _ ≤ ε * Real.log (N : ℝ) := by
      rw [← mul_assoc]
      calc
        _ ≤ (ε / 2) * Real.log (N : ℝ) + (ε / 2) * Real.log (N : ℝ) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hmul hlogN) _
        _ = _ := by ring

end

end EValuesFactorization
