import Mathlib.RingTheory.Etale.Basic

/-! Étaleness on the literal right inclusion of a relative tensor product. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

universe u

variable {Q B H : Type u} [CommRing Q] [CommRing B] [CommRing H]
  [Algebra Q B] [Algebra Q H] [Algebra.Etale Q B]

/-- In the order of factors used for the covered total group, the right
inclusion is étale by base change. -/
theorem etale_relativeTensor_right :
    letI : Algebra H (B ⊗[Q] H) := Algebra.TensorProduct.rightAlgebra
    Algebra.Etale H (B ⊗[Q] H) := by
  letI : Algebra H (B ⊗[Q] H) := Algebra.TensorProduct.rightAlgebra
  let e : H ⊗[Q] B ≃ₐ[H] B ⊗[Q] H :=
    { (Algebra.TensorProduct.comm Q H B).toRingEquiv with
      commutes' := fun _ => rfl }
  exact Algebra.Etale.of_equiv e

/-- A coordinate map equal to the literal right inclusion gives the same
étale algebra structure as that inclusion. -/
theorem etale_of_relativeTensor_right_ringHom (f : H →+* B ⊗[Q] H)
    (hf : f = (Algebra.TensorProduct.includeRight : H →ₐ[Q] B ⊗[Q] H).toRingHom) :
    letI : Algebra H (B ⊗[Q] H) := f.toAlgebra
    Algebra.Etale H (B ⊗[Q] H) := by
  have h : f.toAlgebra = (Algebra.TensorProduct.rightAlgebra : Algebra H (B ⊗[Q] H)) :=
    Algebra.algebra_ext _ _ fun x => DFunLike.congr_fun hf x
  exact h.symm ▸ etale_relativeTensor_right

end

end EValuesFactorization
