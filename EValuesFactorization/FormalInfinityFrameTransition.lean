import EValuesFactorization.FormalInfinityPhaseConstants
import FundamentalMatrixConstants

/-! Phase-stripped infinity frames have constant, phase-preserving transitions. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit
open scoped LaurentSeries Polynomial Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "B" => (LaurentSeries k)[X]

set_option maxHeartbeats 850000 in
/-- Two phase-stripped solutions with identical column phase weights differ
by a ground matrix supported on equal phase blocks. Only the first solution
has to be a fundamental matrix. -/
theorem exists_constantInfinityFrameTransition
    {q : ℕ} (hq : 0 < q) (A : Matrix ι ι B) (phase : ι → k)
    (Y : (Matrix ι ι B)ˣ) (Z : Matrix ι ι B)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation q) Y.val +
      Y.val * Matrix.diagonal (fun j => algebraMap k B (phase j)) = A * Y.val)
    (hZ : matrixDerivative (formalInfinityLaurentLogDerivation q) Z +
      Z * Matrix.diagonal (fun j => algebraMap k B (phase j)) = A * Z) :
    ∃ G : Matrix ι ι k,
      (∀ i j, G i j ≠ 0 → phase i = phase j) ∧ Z = Y.val * (algebraMap k B).mapMatrix G := by
  let D := formalInfinityLaurentLogDerivation (k := k) q
  let e := algebraMap k B
  let Λ := Matrix.diagonal (fun j => e (phase j))
  let T := Y.inv * Z
  have hYT : Y.val * T = Z := by
    change Y.val * (Y.inv * Z) = Z
    rw [← mul_assoc, show Y.val * Y.inv = 1 from Y.mul_inv, one_mul]
  have hT : matrixDerivative D T + T * Λ = Λ * T := by
    apply Y.isUnit.mul_left_cancel
    have hProd := matrixDerivative_mul D Y.val T
    rw [hYT] at hProd
    change matrixDerivative D Z + Z * Λ = A * Z at hZ
    change matrixDerivative D Y.val + Y.val * Λ = A * Y.val at hY
    have hYR := congrArg (· * T) hY
    change (matrixDerivative D Y.val + Y.val * Λ) * T = (A * Y.val) * T at hYR
    rw [add_mul, mul_assoc Y.val Λ T, mul_assoc A Y.val T, hYT] at hYR
    rw [mul_add, ← mul_assoc Y.val T Λ, hYT]
    apply add_left_cancel (a := matrixDerivative D Y.val * T)
    rw [← add_assoc, ← hProd, hZ, hYR]
  have hConst (i j : ι) : ∃ c : k, (c ≠ 0 → phase i = phase j) ∧ T i j = e c := by
    have hi := congrArg (fun M : Matrix ι ι B => M i j) hT
    change D (T i j) + (T * Λ) i j = (Λ * T) i j at hi
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hi
    have hi' : D (T i j) + (phase j - phase i) • T i j = 0 := by
      rw [Algebra.smul_def, map_sub, sub_mul, ← add_sub_assoc, mul_comm (e (phase j)), hi, sub_self]
    by_cases h : phase i = phase j
    · rw [Algebra.smul_def, h, sub_self, map_zero (algebraMap k B), zero_mul, add_zero] at hi'
      obtain ⟨c, hc⟩ := exists_scalar_of_formalInfinityLaurentLogDerivation_eq_zero hq (T i j) hi'
      exact ⟨c, fun _ => h, hc⟩
    · have hzero := eq_zero_of_formalInfinityLaurentLogDerivation_add_weight hq
        (sub_ne_zero.mpr (Ne.symm h)) (T i j) hi'
      exact ⟨0, fun h₀ => (h₀ rfl).elim, hzero.trans (map_zero e).symm⟩
  choose g hSupport hG using hConst
  refine ⟨g, hSupport, ?_⟩
  have hg : e.mapMatrix (Matrix.of g) = T := Matrix.ext fun i j => (hG i j).symm
  exact hYT.symm.trans (congrArg (Y.val * ·) hg.symm)

end EValuesFactorization
