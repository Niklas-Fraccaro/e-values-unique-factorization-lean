import EValuesFactorization.VisibleTateEulerRadius
import EValuesFactorization.ChristolAverageConvergence

/-! A soluble connection admits a companion presentation of bounded Gauss norm. -/

noncomputable section

open EValuesFactorization.TateDisk
open scoped NNReal ENNReal

namespace EValuesFactorization

/-- In the soluble case every normalized companion coefficient has norm
bounded by the appropriate power of the reciprocal disk radius. -/
theorem differentialCompanionRate_le_of_soluble {F : Type*}
    [NontriviallyNormedField F] [IsUltrametricDist F] {d : ℕ}
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (δ : F → F) (c : Fin (d + 1) → F)
    {r : ℝ≥0} (hr : 0 < r) (hδ : ∀ a, ‖δ a‖₊ ≤ r⁻¹ * ‖a‖₊)
    (hSoluble : (r : ℝ≥0∞) ≤ differentialCompanionTaylorRadius δ c) :
    differentialCompanionRate c ≤ r⁻¹ := by
  by_contra! h
  have hPos : 0 < differentialCompanionRate c := (inv_pos.mpr hr).trans h
  have hRate : r⁻¹ * padicFactorialRadius p < differentialCompanionRate c := by
    exact (mul_le_of_le_one_right (zero_le _) (padicFactorialRadius_lt_one p).le).trans_lt h
  have hSmall : padicFactorialRadius p / differentialCompanionRate c < r := by
    apply (div_lt_iff₀ hPos).mpr
    have h' := mul_lt_mul_of_pos_left hRate hr
    simpa only [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] using h'
  rw [differentialCompanionTaylorRadius_eq_of_lt p δ c h hδ] at hSoluble
  exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hSmall)) hSoluble

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

omit [Fact (0 < (1 : ℝ≥0))] in
private theorem unitDiskGaussRadius_zero : unitDiskGaussRadius 0 = 1 := by
  simp [unitDiskGaussRadius]

omit [CompleteSpace K] in
/-- A soluble companion at the unit Gauss point has coefficients of norm at most one. -/
theorem unitDiskGaussFraction_nnnorm_le_one_of_soluble (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (P Q : Fin (d + 1) → TateDisk K 1)
    (hSoluble : unitDiskTateCompanionCappedRadius P Q 0 = 1) (i : Fin (d + 1)) :
    ‖unitDiskGaussFraction 0 (P i) (Q i)‖₊ ≤ 1 := by
  let r := unitDiskGaussRadius 0
  let hr := unitDiskGaussRadius_pos 0
  let E := CompletedGaussField K hr
  letI : NormedAlgebra ℚ_[p] E := completedGaussPadicNormedAlgebra p hr
  let c (j : Fin (d + 1)) : E := unitDiskGaussFraction 0 (P j) (Q j)
  let δ : E → E := completedGaussDerivative hr
  have hCap : (r : ℝ≥0∞) ≤ differentialCompanionTaylorRadius δ c := by
    change (r : ℝ≥0∞) ≤ _
    have hRadius : min (r : ℝ≥0∞) (differentialCompanionTaylorRadius δ c) = (r : ℝ≥0∞) := by
      change unitDiskTateCompanionCappedRadius P Q 0 = (unitDiskGaussRadius 0 : ℝ≥0∞)
      rw [hSoluble, unitDiskGaussRadius_zero, ENNReal.coe_one]
    rw [← hRadius]
    exact min_le_right _ _
  have hRate : differentialCompanionRate c ≤ 1 := by
    have h := differentialCompanionRate_le_of_soluble p δ c hr (nnnorm_completedGaussDerivative_le hr) hCap
    simpa only [r, unitDiskGaussRadius_zero, inv_one] using h
  have h := differentialCompanionRate_weighted_le c (s := 1) hRate i
  simpa only [c, one_pow, mul_one] using h

/-- The unit Gauss-soluble analytic Euler system has a single meromorphic
companion presentation whose coefficient fractions are bounded there. -/
theorem exists_solubleEuler_companion_bounded (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))
    (hSoluble : unitDiskAnalyticEulerCappedRadius G 0 = 1) :
    ∃ (P Q : Fin (d + 1) → TateDisk K 1),
      (∀ i, Q i ≠ 0) ∧
      (∀ x, unitDiskAnalyticEulerCappedRadius G x = unitDiskTateCompanionCappedRadius P Q x) ∧
      ∀ i, ‖unitDiskGaussFraction 0 (P i) (Q i)‖₊ ≤ 1 := by
  obtain ⟨P, Q, hQ, hRadius⟩ := exists_unitDiskTateCompanionSameRadius (analyticEulerOrdinaryMatrix G)
  have hAgreement (x : ℝ) : unitDiskAnalyticEulerCappedRadius G x = unitDiskTateCompanionCappedRadius P Q x :=
    (unitDiskAnalyticEulerCappedRadius_eq_meromorphic G x).trans (hRadius x)
  refine ⟨P, Q, hQ, hAgreement, ?_⟩
  intro i
  apply unitDiskGaussFraction_nnnorm_le_one_of_soluble p P Q _ i
  rwa [← hAgreement]

end EValuesFactorization
