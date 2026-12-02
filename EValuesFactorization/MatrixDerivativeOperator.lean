import EValuesFactorization.DerivativeLatticeSpan
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-! Quantitative matrix differential operators over ultrametric normed rings. -/

noncomputable section

open scoped Matrix

namespace EValuesFactorization

variable {K L ι : Type*} [CommRing K] [NormedCommRing L] [IsUltrametricDist L] [Algebra K L]
  [Fintype ι]

theorem norm_mulVec_le_of_entry_norm_le (M : Matrix ι ι L) (x : ι → L)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ C) : ‖M *ᵥ x‖ ≤ C * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  change ‖∑ j, M i j * x j‖ ≤ C * ‖x‖
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC (norm_nonneg _))
  intro j _
  exact (norm_mul_le _ _).trans (mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hC)

private def derivativeVec (δ : Derivation K L L) : (ι → L) →+ (ι → L) where
  toFun x i := δ (x i)
  map_zero' := funext fun _ => map_zero δ
  map_add' _ _ := funext fun _ => map_add δ _ _

/-- A connection acting on vectors by coordinatewise differentiation minus
left multiplication by its matrix. -/
def matrixDerivativeOperator (δ : Derivation K L L) (M : Matrix ι ι L) : (ι → L) →+ (ι → L) :=
  derivativeVec δ - M.mulVecLin.toAddMonoidHom

omit [IsUltrametricDist L] in
theorem matrixDerivativeOperator_smul (δ : Derivation K L L) (M : Matrix ι ι L)
    (a : L) (x : ι → L) :
    matrixDerivativeOperator δ M (a • x) = a • matrixDerivativeOperator δ M x + δ a • x := by
  have hVec : derivativeVec δ (a • x) = a • derivativeVec δ x + δ a • x := by
    funext i
    change δ (a * x i) = a * δ (x i) + δ a * x i
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (x i)]
  change derivativeVec δ (a • x) - M *ᵥ (a • x) = a • (derivativeVec δ x - M *ᵥ x) + δ a • x
  rw [hVec, Matrix.mulVec_smul, smul_sub]
  abel

omit [IsUltrametricDist L] in
private theorem norm_derivativeVec_le (δ : Derivation K L L) (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖) (x : ι → L) :
    ‖derivativeVec δ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (hδ (x i)).trans (norm_le_pi_norm x i)

theorem norm_matrixDerivativeOperator_le (δ : Derivation K L L) (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖)
    (M : Matrix ι ι L) {C : ℝ} (hC : 1 ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ C) (x : ι → L) :
    ‖matrixDerivativeOperator δ M x‖ ≤ C * ‖x‖ := by
  letI : IsUltrametricDist (ι → L) := isUltrametricDist_finite_pi
  change ‖derivativeVec δ x - M *ᵥ x‖ ≤ _
  have h : ‖derivativeVec δ x‖ ≤ C * ‖x‖ := (norm_derivativeVec_le δ hδ x).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (norm_nonneg x))
  have hUltra := IsUltrametricDist.norm_add_le_max (derivativeVec δ x) (-(M *ᵥ x))
  rw [norm_neg] at hUltra
  rw [sub_eq_add_neg]
  exact hUltra.trans (max_le h (norm_mulVec_le_of_entry_norm_le M x (zero_le_one.trans hC) hM))

/-- Scalar multiplication preserves a bound for the complete orbit of a vector
under a connection with a contractive scalar derivation. -/
theorem norm_iterate_smul_le_of_boundedOrbit {F V : Type*} [NormedField F]
    [NormedAddCommGroup V] [IsUltrametricDist V] [Module F V] [NormSMulClass F V]
    (δ : F → F) (D : V →+ V) (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖)
    (hD : ∀ a x, D (a • x) = a • D x + δ a • x) :
    ∀ (n : ℕ) (x : V) {B : ℝ}, 0 ≤ B →
      (∀ k : ℕ, ‖(D : V → V)^[k] x‖ ≤ B) →
      ∀ a : F, ‖(D : V → V)^[n] (a • x)‖ ≤ ‖a‖ * B := by
  have hAdd (n : ℕ) (u v : V) :
      (D : V → V)^[n] (u + v) = (D : V → V)^[n] u + (D : V → V)^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  intro n
  induction n with
  | zero =>
    intro x B hB hx a
    change ‖a • x‖ ≤ ‖a‖ * B
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hx 0) (norm_nonneg _)
  | succ n ih =>
    intro x B hB hx a
    rw [Function.iterate_succ_apply, hD, hAdd]
    have hShift (k : ℕ) : ‖(D : V → V)^[k] (D x)‖ ≤ B := by
      rw [← Function.iterate_succ_apply]
      exact hx (k + 1)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (ih (D x) hB hShift a)
        ((ih x hB hx (δ a)).trans (mul_le_mul_of_nonneg_right (hδ a) hB)))


end EValuesFactorization
