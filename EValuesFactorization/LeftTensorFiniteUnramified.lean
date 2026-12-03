import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Unramified.Basic

/-! Tensoring a finite unramified homomorphism in its left factor preserves both properties. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k A B X : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing X]
  [Algebra k A] [Algebra k B] [Algebra k X]

set_option maxHeartbeats 1300000 in
/-- The literal left tensor map is base change of the original map. The
comparison is linear for precisely that algebra structure on its target. -/
def leftTensorMapBaseChangeEquiv (i : A →ₐ[k] B) :
    letI : Algebra A B := i.toRingHom.toAlgebra
    let R := A ⊗[k] X
    let t := Algebra.TensorProduct.map i (AlgHom.id k X)
    letI : Algebra R (B ⊗[k] X) := t.toRingHom.toAlgebra
    (R ⊗[A] B) ≃ₐ[R] B ⊗[k] X := by
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom i
  intro R t
  letI : Algebra R (B ⊗[k] X) := t.toRingHom.toAlgebra
  let e := (Algebra.TensorProduct.comm A R B).trans (Algebra.TensorProduct.cancelBaseChange k A A B X)
  refine { e.toRingEquiv with commutes' := ?_ }
  intro x
  change e (x ⊗ₜ[A] (1 : B)) = t x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a x =>
    change (Algebra.TensorProduct.cancelBaseChange k A A B X)
      ((Algebra.TensorProduct.comm A R B) ((a ⊗ₜ[k] x) ⊗ₜ[A] (1 : B))) = _
    rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
      Algebra.smul_def, mul_one]
    exact (Algebra.TensorProduct.map_tmul i (AlgHom.id k X) a x).symm

/-- Finite left tensor maps are finite over their literal source. -/
theorem finite_leftTensorMap (i : A →ₐ[k] B)
    (h : letI : Algebra A B := i.toRingHom.toAlgebra; Module.Finite A B) :
    let t := Algebra.TensorProduct.map i (AlgHom.id k X)
    letI : Algebra (A ⊗[k] X) (B ⊗[k] X) := t.toRingHom.toAlgebra
    Module.Finite (A ⊗[k] X) (B ⊗[k] X) := by
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : Module.Finite A B := h
  intro t
  letI : Algebra (A ⊗[k] X) (B ⊗[k] X) := t.toRingHom.toAlgebra
  exact Module.Finite.of_surjective (leftTensorMapBaseChangeEquiv (X := X) i).toAlgHom.toLinearMap
    (leftTensorMapBaseChangeEquiv (X := X) i).surjective

/-- Formally unramified left tensor maps are formally unramified over their literal source. -/
theorem formallyUnramified_leftTensorMap (i : A →ₐ[k] B)
    (h : letI : Algebra A B := i.toRingHom.toAlgebra; Algebra.FormallyUnramified A B) :
    let t := Algebra.TensorProduct.map i (AlgHom.id k X)
    letI : Algebra (A ⊗[k] X) (B ⊗[k] X) := t.toRingHom.toAlgebra
    Algebra.FormallyUnramified (A ⊗[k] X) (B ⊗[k] X) := by
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : Algebra.FormallyUnramified A B := h
  intro t
  letI : Algebra (A ⊗[k] X) (B ⊗[k] X) := t.toRingHom.toAlgebra
  exact Algebra.FormallyUnramified.of_equiv (leftTensorMapBaseChangeEquiv (X := X) i)

end EValuesFactorization
