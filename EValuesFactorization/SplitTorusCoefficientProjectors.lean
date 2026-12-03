import WideE.TorusHopfCoordinates
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Coefficient matrices of a split torus representation are orthogonal idempotents. -/

namespace EValuesFactorization

noncomputable section

open scoped Matrix TensorProduct

variable {k Λ ι : Type*} [Field k] [CommGroup Λ] [Fintype ι]

private def torusTensorCoefficient (a b : Λ) :
    (MonoidAlgebra k Λ ⊗[k] MonoidAlgebra k Λ) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (Finsupp.lapply a) (Finsupp.lapply b))

private theorem torusTensorCoefficient_tmul (a b : Λ) (x y : MonoidAlgebra k Λ) :
    torusTensorCoefficient a b (x ⊗ₜ[k] y) = x a * y b := rfl

private theorem torusTensorCoefficient_comul [DecidableEq Λ] (a b : Λ) (x : MonoidAlgebra k Λ) :
    torusTensorCoefficient a b (Coalgebra.comul (R := k) x) = if a = b then x a else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs <;> simp
  | single g x =>
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul, torusTensorCoefficient_tmul]
    by_cases hab : a = b
    · subst b
      by_cases ha : g = a
      · subst g
        simp [Finsupp.single_apply]
      · simp [ha, Finsupp.single_apply]
    · by_cases ha : g = a
      · subst g
        simp [hab, Finsupp.single_apply]
      · simp [hab, ha, Finsupp.single_apply]

/-- Take a single character coefficient in every matrix entry. -/
def torusCoefficientMatrix (M : Matrix ι ι (MonoidAlgebra k Λ)) (a : Λ) : Matrix ι ι k :=
  fun i j => M i j a

/-- Comultiplication identifies matrix products of the character
coefficients as the mutually orthogonal projections. -/
theorem torusCoefficientMatrix_mul [DecidableEq Λ]
    (M : Matrix ι ι (MonoidAlgebra k Λ))
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j)
    (a b : Λ) :
    torusCoefficientMatrix M a * torusCoefficientMatrix M b =
      if a = b then torusCoefficientMatrix M a else 0 := by
  apply Matrix.ext
  intro i j
  have h := congrArg (torusTensorCoefficient a b) (hΔ i j)
  rw [torusTensorCoefficient_comul, map_sum] at h
  simp only [torusTensorCoefficient_tmul] at h
  rw [Matrix.mul_apply]
  split_ifs at h ⊢
  · exact h.symm
  · exact h.symm

end

end EValuesFactorization
