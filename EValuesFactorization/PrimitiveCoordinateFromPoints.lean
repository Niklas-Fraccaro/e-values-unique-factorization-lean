import EValuesFactorization.GeometricIntegrality
import WideE.HopfPointGroup
import WideE.ScalarHopfIdeal

/-! Polynomial additive coordinates detected on pairs of closed group points. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

open WideE

variable {k A : Type*} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]

/-- In an integral affine group, an additive function on the algebraic
points is a primitive coordinate in the Hopf algebra. -/
theorem primitive_of_additiveOnPoints (a : A)
    (ha : ∀ p q : A →ₐ[k] k, hopfPointMul p q a = p a + q a) :
    Coalgebra.comul (R := k) a = a ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] a ∧
      Coalgebra.counit (R := k) a = 0 := by
  let T := A ⊗[k] A
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType A T := Algebra.FiniteType.baseChange (R := k) A
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  constructor
  · by_contra h
    let b : T := Coalgebra.comul (R := k) a - (a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a)
    obtain ⟨e, he⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (show b ≠ 0 from sub_ne_zero.mpr h)
    let p : A →ₐ[k] k := e.comp Algebra.TensorProduct.includeLeft
    let q : A →ₐ[k] k := e.comp Algebra.TensorProduct.includeRight
    have hPQ : e = tensorPoint p q := by
      apply Algebra.TensorProduct.ext'
      intro x y
      rw [tensorPoint_tmul]
      change e (x ⊗ₜ[k] y) = e (x ⊗ₜ[k] (1 : A)) * e ((1 : A) ⊗ₜ[k] y)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have heq : tensorPoint p q (Coalgebra.comul (R := k) a) = p a + q a := ha p q
    apply he
    rw [hPQ]
    change tensorPoint p q (Coalgebra.comul (R := k) a - (a ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] a)) = 0
    rw [map_sub, map_add, heq, tensorPoint_tmul, tensorPoint_tmul, map_one, map_one, mul_one, one_mul, sub_self]
  · letI : Group (A →ₐ[k] k) := hopfPointGroup
    have h₀ : (1 : A →ₐ[k] k) a = (1 : A →ₐ[k] k) a + (1 : A →ₐ[k] k) a := by
      simpa only [show hopfPointMul (1 : A →ₐ[k] k) 1 = 1 from mul_one (1 : A →ₐ[k] k)]
        using ha 1 1
    change (1 : A →ₐ[k] k) a = 0
    exact (add_left_cancel ((add_zero _).trans h₀)).symm

end EValuesFactorization
