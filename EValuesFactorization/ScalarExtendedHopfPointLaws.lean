import EValuesFactorization.GeometricOpenGeneration
import WideE.HopfQuotientBaseChange

/-! Scalar extension of an affine point preserves the literal group operations and factor maps. -/

noncomputable section

open WideE StrictEUnit
open scoped TensorProduct

namespace EValuesFactorization

variable {k J H B V : Type*} [Field k] [Field J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [CommRing B] [HopfAlgebra k B]
  [CommRing V] [Algebra J V] [Algebra k V] [IsScalarTower k J V]

/-- Restriction to the original coordinate ring determines the scalar-extended point. -/
theorem scalarExtendedPoint_ext {p q : J ⊗[k] H →ₐ[J] V}
    (h : (p.restrictScalars k).comp Algebra.TensorProduct.includeRight =
      (q.restrictScalars k).comp Algebra.TensorProduct.includeRight) : p = q := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    exact (p.commutes a).trans (q.commutes a).symm
  · exact h

/-- Extending scalar-valued points commutes with group multiplication. -/
theorem scalarExtendPoint_mul (p q : H →ₐ[k] V) :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    scalarExtendPoint (A := J) (hopfPointMul p q) =
      hopfPointMul (scalarExtendPoint (A := J) p) (scalarExtendPoint (A := J) q) := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  apply scalarExtendedPoint_ext
  rw [scalarExtendedPoint_restrict_mul]
  have hr (f : H →ₐ[k] V) : ((scalarExtendPoint (A := J) f).restrictScalars k).comp
      Algebra.TensorProduct.includeRight = f := AlgHom.ext fun a => scalarExtendPoint_one_tmul f a
  rw [hr, hr, hr]

/-- Extending scalar-valued points carries the identity to the identity. -/
theorem scalarExtendPoint_one :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    scalarExtendPoint (A := J) (hopfPointOne : H →ₐ[k] V) = hopfPointOne := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  apply scalarExtendedPoint_ext
  apply AlgHom.ext
  intro a
  change (scalarExtendPoint (A := J) (hopfPointOne : H →ₐ[k] V)) ((1 : J) ⊗ₜ[k] a) =
    algebraMap J V (baseChangeCounit J ((1 : J) ⊗ₜ[k] a))
  rw [scalarExtendPoint_one_tmul, baseChangeCounit_tmul, one_mul]
  exact IsScalarTower.algebraMap_apply k J V (Coalgebra.counit (R := k) a)

/-- Extending a point commutes with restriction along the extended Hopf map. -/
theorem scalarExtendPoint_comp_bialgHom (π : H →ₐc[k] B) (p : B →ₐ[k] V) :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    letI : HopfAlgebra J (J ⊗[k] B) := hopfScalarExtension J
    scalarExtendPoint (A := J) (p.comp (π : H →ₐ[k] B)) =
      (scalarExtendPoint (A := J) p).comp (scalarExtendBialgHom (F := J) π : (J ⊗[k] H) →ₐ[J] (J ⊗[k] B)) := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  letI : HopfAlgebra J (J ⊗[k] B) := hopfScalarExtension J
  apply Algebra.TensorProduct.ext'
  intro a b
  change (scalarExtendPoint (A := J) (p.comp (π : H →ₐ[k] B))) (a ⊗ₜ[k] b) =
    (scalarExtendPoint (A := J) p) (scalarExtendBialgHom (F := J) π (a ⊗ₜ[k] b))
  rw [scalarExtendBialgHom_tmul, scalarExtendPoint_tmul, scalarExtendPoint_tmul]
  rfl

end EValuesFactorization
