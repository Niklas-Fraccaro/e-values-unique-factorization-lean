import EValuesFactorization.VisibleTateCompanionRadius
import EValuesFactorization.ChristolAverageConvergence

/-! A rank-dependent upper bound for unit-Gauss companion coefficients. -/

noncomputable section

open EValuesFactorization.TateDisk
open scoped NNReal ENNReal

namespace EValuesFactorization

/-- At a unit derivation bound, the capped Taylor radius is positive, and
every companion coefficient is bounded by the maximum of one and the rank
power of the factorial radius divided by the capped radius. -/
theorem differentialCompanionGaussBound {F : Type*}
    [NontriviallyNormedField F] [IsUltrametricDist F] {d : ℕ}
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (δ : F → F) (c : Fin (d + 1) → F)
    (hδ : ∀ a, ‖δ a‖₊ ≤ ‖a‖₊) :
    let R := min 1 (differentialCompanionTaylorRadius δ c)
    0 < R ∧ ∀ i, ‖c i‖₊ ≤ max 1 ((padicFactorialRadius p / R.toNNReal) ^ (d + 1)) := by
  let R := min 1 (differentialCompanionTaylorRadius δ c)
  let s := differentialCompanionRate c
  let ω := padicFactorialRadius p
  have hD (a : F) : ‖δ a‖₊ ≤ (1 : ℝ≥0) * ‖a‖₊ := by rw [one_mul]; exact hδ a
  have hω : 0 < ω := padicFactorialRadius_pos p
  have hω₁ : ω ≤ 1 := (padicFactorialRadius_lt_one p).le
  have hs₀ : (0 : ℝ≥0) < max 1 s := zero_lt_one.trans_le (le_max_left _ _)
  have hLower : ((ω / max 1 s : ℝ≥0) : ℝ≥0∞) ≤ differentialCompanionTaylorRadius δ c :=
    factorial_div_le_differentialCompanionTaylorRadius p δ c hs₀ (le_max_left _ _) hD (le_max_right _ _)
  have hPos : 0 < R := lt_min zero_lt_one ((ENNReal.coe_pos.mpr (div_pos hω hs₀)).trans_le hLower)
  refine ⟨hPos, fun i => ?_⟩
  by_cases hs : s ≤ 1
  · have hC := differentialCompanionRate_weighted_le c (s := 1) hs i
    rw [one_pow, mul_one, one_pow] at hC
    exact hC.trans (le_max_left _ _)
  · have hs₁ : 1 < s := lt_of_not_ge hs
    have hsPos : 0 < s := zero_lt_one.trans hs₁
    have hR : R = ((ω / s : ℝ≥0) : ℝ≥0∞) := by
      change min 1 (differentialCompanionTaylorRadius δ c) = _
      rw [differentialCompanionTaylorRadius_eq_of_lt p δ c hs₁ hD]
      apply min_eq_right
      exact_mod_cast (div_le_iff₀ hsPos).mpr (by simpa only [one_mul] using hω₁.trans hs₁.le)
    have hRatio : ω / R.toNNReal = s := by
      rw [hR, ENNReal.toNNReal_coe, div_div_eq_mul_div, mul_div_cancel_left₀ _ hω.ne']
    have hi : (1 : ℝ≥0) ≤ s ^ (i : ℕ) := by
      simpa only [one_pow] using pow_le_pow_left' hs₁.le (i : ℕ)
    have hC : ‖c i‖₊ ≤ s ^ (d + 1) := by
      calc
        ‖c i‖₊ = ‖c i‖₊ * 1 := (mul_one _).symm
        _ ≤ ‖c i‖₊ * s ^ (i : ℕ) := mul_le_mul_left' hi _
        _ ≤ _ := differentialCompanionRate_weighted_le c (s := s) le_rfl i
    change ‖c i‖₊ ≤ max 1 ((ω / R.toNNReal) ^ (d + 1))
    rw [hRatio]
    exact hC.trans (le_max_right _ _)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

/-- The unit Gauss norm of a Tate companion coefficient is bounded in
terms of the actual capped companion radius. -/
theorem unitDiskTateCompanionGaussBound (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (P Q : Fin (d + 1) → TateDisk K 1) :
    let R := unitDiskTateCompanionCappedRadius P Q 0
    0 < R ∧ ∀ i, ‖unitDiskGaussFraction 0 (P i) (Q i)‖₊ ≤
      max 1 ((padicFactorialRadius p / R.toNNReal) ^ (d + 1)) := by
  let r := unitDiskGaussRadius 0
  let hr := unitDiskGaussRadius_pos 0
  let E := CompletedGaussField K hr
  letI : NormedAlgebra ℚ_[p] E := completedGaussPadicNormedAlgebra p hr
  let c (i : Fin (d + 1)) : E := unitDiskGaussFraction 0 (P i) (Q i)
  let δ : E → E := completedGaussDerivative hr
  have hR : r = 1 := by simp [r, unitDiskGaussRadius]
  have hδ (a : E) : ‖δ a‖₊ ≤ ‖a‖₊ := by
    have h : ‖δ a‖₊ ≤ r⁻¹ * ‖a‖₊ := nnnorm_completedGaussDerivative_le hr a
    rwa [hR, inv_one, one_mul] at h
  change 0 < min (r : ℝ≥0∞) (differentialCompanionTaylorRadius δ c) ∧
    ∀ i, ‖c i‖₊ ≤ max 1 ((padicFactorialRadius p /
      (min (r : ℝ≥0∞) (differentialCompanionTaylorRadius δ c)).toNNReal) ^ (d + 1))
  have hCap : (r : ℝ≥0∞) = 1 := by rw [hR, ENNReal.coe_one]
  rw [hCap]
  exact differentialCompanionGaussBound p δ c hδ

end EValuesFactorization
