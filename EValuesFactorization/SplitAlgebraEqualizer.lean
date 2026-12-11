import Mathlib.RingTheory.TensorProduct.Basic

/-! Equalizers for a scalar extension with a linear retraction. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

/-- Tensoring a linear retraction of the coefficient inclusion gives
a retraction of the right tensor inclusion. -/
def tensorRightLinearRetraction
    {R B X : Type*} [CommRing R] [CommRing B] [CommRing X] [Algebra R B] [Algebra R X]
    (p : B →ₗ[R] R) : B ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap.comp (TensorProduct.map p LinearMap.id)

theorem tensorRightLinearRetraction_tmul
    {R B X : Type*} [CommRing R] [CommRing B] [CommRing X] [Algebra R B] [Algebra R X]
    (p : B →ₗ[R] R) (b : B) (x : X) :
    tensorRightLinearRetraction p (b ⊗ₜ[R] x) = p b • x := by
  rw [tensorRightLinearRetraction, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

set_option maxHeartbeats 650000 in
/-- An element after scalar extension that agrees under the two maps to
the double tensor product comes from the original algebra. -/
theorem eq_includeRight_of_eq_doubleBaseChange
    {R B X : Type*} [CommRing R] [CommRing B] [CommRing X] [Algebra R B] [Algebra R X]
    (p : B →ₗ[R] R) (hp : p 1 = 1) (z : B ⊗[R] X)
    (h : Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B) (AlgHom.id R X) z =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B) (AlgHom.id R X) z) :
    (Algebra.TensorProduct.includeRight : X →ₐ[R] B ⊗[R] X)
      (tensorRightLinearRetraction p z) = z := by
  let l := Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B) (AlgHom.id R X)
  let r := Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B) (AlgHom.id R X)
  let e : (B ⊗[R] B) ⊗[R] X →ₗ[R] B ⊗[R] X :=
    TensorProduct.map (tensorRightLinearRetraction p) LinearMap.id
  let i : X →ₐ[R] B ⊗[R] X := Algebra.TensorProduct.includeRight
  have hl (w : B ⊗[R] X) : e (l w) = i (tensorRightLinearRetraction p w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b x =>
        dsimp only [l, e]
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.map_tmul,
          LinearMap.id_apply, tensorRightLinearRetraction_tmul]
        change tensorRightLinearRetraction p (b ⊗ₜ[R] (1 : B)) ⊗ₜ[R] x =
          (1 : B) ⊗ₜ[R] (p b • x)
        rw [tensorRightLinearRetraction_tmul, TensorProduct.smul_tmul]
  have hr (w : B ⊗[R] X) : e (r w) = w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b x =>
        dsimp only [r, e]
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.map_tmul,
          LinearMap.id_apply]
        change tensorRightLinearRetraction p ((1 : B) ⊗ₜ[R] b) ⊗ₜ[R] x = _
        rw [tensorRightLinearRetraction_tmul, hp, one_smul]
  exact (hl z).symm.trans ((congrArg e h).trans (hr z))

end

end EValuesFactorization
