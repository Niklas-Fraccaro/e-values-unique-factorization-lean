import EValuesFactorization.GeometricIntegrality
import WideE.ConnectedTensor
import WideE.HopfProductDerivative

/-! A product of two integral affine parameter spaces gives a prime orbit-closure ideal. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k H A C : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing C] [Algebra k C] [IsDomain C] [Algebra.FiniteType k C]

set_option maxHeartbeats 1300000 in
/-- The ideal of functions vanishing on the product of two integral
families translated by a fixed group point is prime. -/
theorem exists_prime_vanishingIdeal_of_orbitProduct
    (l : H →ₐ[k] A) (n : H →ₐ[k] k) (r : H →ₐ[k] C) :
    ∃ P : Ideal H, P.IsPrime ∧ ∀ x : H, x ∈ P ↔
      ∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k,
        hopfPointMul (hopfPointMul (p.comp l) n) (q.comp r) x = 0 := by
  let T := A ⊗[k] C
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType A T := Algebra.FiniteType.baseChange (R := k) A
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let a : H →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp l
  let b : H →ₐ[k] T := Algebra.TensorProduct.includeRight.comp r
  let m := (Algebra.ofId k T).comp n
  let f := hopfPointMul (hopfPointMul a m) b
  have hEval (p : A →ₐ[k] k) (q : C →ₐ[k] k) :
      (tensorPoint p q).comp f = hopfPointMul (hopfPointMul (p.comp l) n) (q.comp r) := by
    have hp : (tensorPoint p q).comp (Algebra.TensorProduct.includeLeft : A →ₐ[k] T) = p := by
      apply AlgHom.ext
      intro x
      change tensorPoint p q (x ⊗ₜ[k] (1 : C)) = _
      rw [tensorPoint_tmul, map_one, mul_one]
    have hq : (tensorPoint p q).comp (Algebra.TensorProduct.includeRight : C →ₐ[k] T) = q := by
      apply AlgHom.ext
      intro x
      change tensorPoint p q ((1 : A) ⊗ₜ[k] x) = _
      rw [tensorPoint_tmul, map_one, one_mul]
    have hn : (tensorPoint p q).comp m = n := by
      apply AlgHom.ext
      intro x
      exact (tensorPoint p q).commutes (n x)
    change (tensorPoint p q).comp (hopfPointMul (hopfPointMul a m) b) = _
    rw [hopfPointMul_postcompose, hopfPointMul_postcompose, hn]
    change hopfPointMul (hopfPointMul ((tensorPoint p q).comp (Algebra.TensorProduct.includeLeft.comp l)) n)
      ((tensorPoint p q).comp (Algebra.TensorProduct.includeRight.comp r)) = _
    rw [← AlgHom.comp_assoc, hp, ← AlgHom.comp_assoc, hq]
  have hAll (p : T →ₐ[k] k) :
      p = tensorPoint (p.comp Algebra.TensorProduct.includeLeft) (p.comp Algebra.TensorProduct.includeRight) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    rw [tensorPoint_tmul]
    change p (x ⊗ₜ[k] y) = p (x ⊗ₜ[k] (1 : C)) * p ((1 : A) ⊗ₜ[k] y)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _, fun x => ?_⟩
  change f x = 0 ↔ _
  constructor
  · intro hx p q
    rw [← hEval, AlgHom.comp_apply, hx, map_zero]
  · intro hx
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_eq_zero_at_points (k := k)
    intro p
    have h := DFunLike.congr_fun (hEval (p.comp Algebra.TensorProduct.includeLeft)
      (p.comp Algebra.TensorProduct.includeRight)) x
    rw [← hAll p, AlgHom.comp_apply] at h
    exact h.trans (hx _ _)

end

end EValuesFactorization
