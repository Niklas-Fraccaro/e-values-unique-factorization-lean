import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Derivation.Basic

/-! Phase columns independent over constants give independent connection jets. -/

noncomputable section

open scoped BigOperators

namespace EValuesFactorization

variable {K F V ι : Type*} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module F V]

/-- If the coefficient field has no new constants or nonzero linear
exponentials, independent vectors in each constant phase have independent
connection jets over the coefficient field. -/
theorem linearIndependent_of_phaseConnectionVectors (d : Derivation K F F) (D : V →+ V)
    (hLeibniz : ∀ a w, D (a • w) = d a • w + a • D w)
    (phase : ι → K) (v : ι → V)
    (hPhase : ∀ j, D (v j) = -(algebraMap K F (phase j)) • v j)
    (hEigen : ∀ (a : K) (u : F), d u = algebraMap K F a * u → u ≠ 0 →
      a = 0 ∧ ∃ c : K, algebraMap K F c = u)
    (hConstant : ∀ (a : K) (s : Finset ι) (c : ι → K),
      (∀ j ∈ s, c j ≠ 0 → phase j = a) →
      (∑ j ∈ s, algebraMap K F (c j) • v j) = 0 → ∀ j ∈ s, c j = 0) :
    LinearIndependent F v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hc i hi
    by_contra hci
    let a (j : ι) := c j / c i
    have hai : a i = 1 := div_self hci
    have haRel : ∑ j ∈ s, a j • v j = 0 := by
      have h := congrArg (fun w : V => (c i)⁻¹ • w) hc
      simpa only [Finset.smul_sum, smul_zero, smul_smul, a, div_eq_mul_inv, mul_comm (c i)⁻¹] using h
    let α (j : ι) := algebraMap K F (phase j)
    let b (j : ι) := d (a j) - (α j - α i) * a j
    have hbi : b i = 0 := by simp [b, hai, d.map_one_eq_zero]
    have hbRel : ∑ j ∈ s, b j • v j = 0 := by
      have hDiff := congrArg D haRel
      have hScalar := congrArg (fun w : V => α i • w) haRel
      simp only [map_sum, map_zero, hLeibniz, hPhase, smul_smul] at hDiff
      simp only [Finset.smul_sum, smul_zero, smul_smul] at hScalar
      have hTerm (j : ι) : b j • v j =
          (d (a j) • v j + (a j * -α j) • v j) + (α i * a j) • v j := by
        rw [← add_smul, ← add_smul]
        congr 1
        dsimp only [b]
        ring
      change (∑ j ∈ s, (d (a j) • v j + (a j * -α j) • v j)) = 0 at hDiff
      simp only [hTerm]
      rw [Finset.sum_add_distrib, hDiff, hScalar, zero_add]
    have hbErase : ∑ j ∈ s.erase i, b j • v j = 0 := by
      simpa only [hbi, zero_smul, add_zero] using (Finset.sum_erase_add s (fun j => b j • v j) hi).trans hbRel
    have hZero (j : ι) (hj : j ∈ s) : b j = 0 := by
      by_cases hji : j = i
      · simpa only [hji] using hbi
      · exact ih (s.erase i) (Finset.erase_ssubset hi) b hbErase j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    have hDesc (j : ι) : ∃ x : K, (j ∈ s → algebraMap K F x = a j) ∧ (x ≠ 0 → phase j = phase i) := by
      by_cases hj : j ∈ s
      · by_cases haj : a j = 0
        · exact ⟨0, fun _ => (map_zero _).trans haj.symm, fun h => (h rfl).elim⟩
        · have hDer := sub_eq_zero.mp (hZero j hj)
          change d (a j) = (algebraMap K F (phase j) - algebraMap K F (phase i)) * a j at hDer
          rw [← map_sub] at hDer
          obtain ⟨hPhaseEq, x, hx⟩ := hEigen (phase j - phase i) (a j) hDer haj
          exact ⟨x, fun _ => hx, fun _ => sub_eq_zero.mp hPhaseEq⟩
      · exact ⟨0, fun h => (hj h).elim, fun h => (h rfl).elim⟩
    choose coef hCoef hPhaseEq using hDesc
    have hCoefRel : (∑ j ∈ s, algebraMap K F (coef j) • v j) = 0 := by
      rw [← haRel]
      exact Finset.sum_congr rfl fun j hj => by rw [hCoef j hj]
    have hci₀ := hConstant (phase i) s coef (fun j _ => hPhaseEq j) hCoefRel i hi
    have h := hCoef i hi
    rw [hci₀, map_zero, hai] at h
    exact zero_ne_one h

end EValuesFactorization
