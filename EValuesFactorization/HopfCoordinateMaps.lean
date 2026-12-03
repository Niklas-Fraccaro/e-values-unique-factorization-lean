import Mathlib.RingTheory.HopfAlgebra.Basic

/-! Hopf algebra operations stated as maps of affine coordinate algebras. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- Multiply two inputs from a tensor square in the coordinate ring. -/
def multiplyCoordinateMap : S ⊗[k] S →ₐ[k] S :=
  Algebra.TensorProduct.lift (AlgHom.id k S) (AlgHom.id k S) fun _ _ => Commute.all _ _

@[simp] theorem multiplyCoordinateMap_tmul (x y : S) :
    (multiplyCoordinateMap (k := k)) (x ⊗ₜ[k] y) = x * y := rfl

/-- Regular multiplication, identity and inversion maps satisfying the
affine group identities give a commutative Hopf algebra. -/
def hopfAlgebraOfCoordinateMaps
    (d : S →ₐ[k] S ⊗[k] S) (e : S →ₐ[k] k) (s : S →ₐ[k] S)
    (hAssoc : (Algebra.TensorProduct.assoc k S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map d (AlgHom.id k S)).comp d) =
        (Algebra.TensorProduct.map (AlgHom.id k S) d).comp d)
    (hLeft : (Algebra.TensorProduct.map e (AlgHom.id k S)).comp d =
      (Algebra.TensorProduct.lid k S).symm)
    (hRight : (Algebra.TensorProduct.map (AlgHom.id k S) e).comp d =
      (Algebra.TensorProduct.rid k k S).symm)
    (hInvLeft : multiplyCoordinateMap.comp ((Algebra.TensorProduct.map s (AlgHom.id k S)).comp d) =
      (Algebra.ofId k S).comp e)
    (hInvRight : multiplyCoordinateMap.comp ((Algebra.TensorProduct.map (AlgHom.id k S) s).comp d) =
      (Algebra.ofId k S).comp e) :
    HopfAlgebra k S where
  toBialgebra := Bialgebra.ofAlgHom d e hAssoc hLeft hRight
  antipode := s.toLinearMap
  mul_antipode_rTensor_comul := by
    have hTensor : LinearMap.mul' k S ∘ₗ s.toLinearMap.rTensor S =
        (multiplyCoordinateMap.comp (Algebra.TensorProduct.map s (AlgHom.id k S))).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp
    apply LinearMap.ext
    intro a
    change (LinearMap.mul' k S ∘ₗ s.toLinearMap.rTensor S) (d a) = algebraMap k S (e a)
    rw [hTensor]
    exact AlgHom.congr_fun hInvLeft a
  mul_antipode_lTensor_comul := by
    have hTensor : LinearMap.mul' k S ∘ₗ s.toLinearMap.lTensor S =
        (multiplyCoordinateMap.comp (Algebra.TensorProduct.map (AlgHom.id k S) s)).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp
    apply LinearMap.ext
    intro a
    change (LinearMap.mul' k S ∘ₗ s.toLinearMap.lTensor S) (d a) = algebraMap k S (e a)
    rw [hTensor]
    exact AlgHom.congr_fun hInvRight a

end EValuesFactorization
