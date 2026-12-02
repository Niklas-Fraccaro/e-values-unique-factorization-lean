import EValuesFactorization.DworkNormReduction
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Residue fields of ultrametric unit balls and the uniformizer gap. -/

noncomputable section

open scoped NNReal

namespace EValuesFactorization

section Residue

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The open unit ball is an ideal of the closed unit ball. -/
def normResidueIdeal (K : Type*) [NormedField K] [IsUltrametricDist K] : Ideal (normUnitBall K) where
  carrier := {a | ‖(a : K)‖ < 1}
  zero_mem' := by
    change ‖(0 : K)‖ < 1
    rw [norm_zero]
    exact zero_lt_one
  add_mem' {a b} ha hb :=
    (IsUltrametricDist.norm_add_le_max (a : K) (b : K)).trans_lt (max_lt ha hb)
  smul_mem' a b hb := by
    change ‖(a : K) * (b : K)‖ < 1
    calc
      _ = ‖(a : K)‖ * ‖(b : K)‖ := norm_mul _ _
      _ ≤ ‖(b : K)‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right a.property (norm_nonneg (b : K))
      _ < 1 := hb

private theorem isUnit_unitBall_of_norm_eq_one (a : normUnitBall K) (ha : ‖(a : K)‖ = 1) :
    IsUnit a := by
  have hNonzero : (a : K) ≠ 0 := by intro h; rw [h, norm_zero] at ha; exact zero_ne_one ha
  let b : normUnitBall K := ⟨(a : K)⁻¹, by change ‖(a : K)⁻¹‖ ≤ 1; rw [norm_inv, ha, inv_one]⟩
  refine ⟨⟨a, b, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · exact mul_inv_cancel₀ hNonzero
  · exact inv_mul_cancel₀ hNonzero

instance normResidueIdeal_isMaximal : (normResidueIdeal K).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  refine ⟨?_, fun J a _ ha hJ => ?_⟩
  · change ¬ ‖(1 : K)‖ < 1
    rw [norm_one]
    exact lt_irrefl 1
  · change ¬ ‖(a : K)‖ < 1 at ha
    have h := isUnit_unitBall_of_norm_eq_one a (le_antisymm a.property (le_of_not_gt ha))
    simp [J.eq_top_of_isUnit_mem hJ h]

/-- The residue field of a nonarchimedean normed field. -/
abbrev NormResidueField (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  (normUnitBall K) ⧸ normResidueIdeal K

noncomputable instance normResidueField_instField : Field (NormResidueField K) :=
  Ideal.Quotient.field (normResidueIdeal K)

/-- Reduction of a coefficient in the closed unit ball. -/
def normResidueMap (K : Type*) [NormedField K] [IsUltrametricDist K] :
    normUnitBall K →+* NormResidueField K :=
  Ideal.Quotient.mk (normResidueIdeal K)

theorem normResidueMap_surjective : Function.Surjective (normResidueMap K) :=
  Ideal.Quotient.mk_surjective

theorem normResidueMap_eq_zero_iff (a : normUnitBall K) :
    normResidueMap K a = 0 ↔ ‖(a : K)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

end Residue

section Gap

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Compactness of the open unit ball supplies a largest nonzero norm
strictly below one. -/
theorem exists_uniformizer_normGap_of_proper [ProperSpace K] :
    ∃ π : K, π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖ := by
  let S := Metric.ball (0 : K) 1
  have hS : IsCompact S := (isCompact_closedBall (0 : K) 1).of_isClosed_subset
    (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
  obtain ⟨x, hx₀, hx⟩ := NormedField.exists_norm_lt_one K
  have hMem : x ∈ S := by simpa only [S, Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨π, hπ, hMax⟩ := hS.exists_isMaxOn ⟨x, hMem⟩ continuous_norm.continuousOn
  refine ⟨π, norm_pos_iff.mp (hx₀.trans_le (hMax hMem)), ?_, fun y hy => hMax ?_⟩
  · simpa only [S, Metric.mem_ball, dist_zero_right] using hπ
  · simpa only [S, Metric.mem_ball, dist_zero_right] using hy

theorem exists_uniformizer_normGap [LocallyCompactSpace K] :
    ∃ π : K, π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖ := by
  letI : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  exact exists_uniformizer_normGap_of_proper

end Gap

/-- A finite-dimensional normed extension of the p-adic numbers has a
uniformizer norm gap, via properness of the finite-dimensional normed space. -/
theorem exists_uniformizer_normGap_of_finiteDimensional_padic
    (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∃ π : K, π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖ := by
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  exact exists_uniformizer_normGap_of_proper

end EValuesFactorization
