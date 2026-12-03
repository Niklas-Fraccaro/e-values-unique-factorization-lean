import WideE.HopfQuotientBaseChange

/-! Scalar extension and the three-factor tensor chart agree on their literal coordinates. -/

noncomputable section

open StrictEUnit
open scoped TensorProduct

namespace EValuesFactorization

variable (k J A B C : Type*) [Field k] [Field J] [Algebra k J]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- Reassociate the three factorwise scalar extensions into a single scalar extension. -/
def tripleTensorBaseChangeEquiv :
    (((J ⊗[k] A) ⊗[J] (J ⊗[k] B)) ⊗[J] (J ⊗[k] C)) ≃ₐ[J]
      J ⊗[k] ((A ⊗[k] B) ⊗[k] C) :=
  (Algebra.TensorProduct.congr (algebraTensorBaseChangeEquiv J A B) (AlgEquiv.refl :
    (J ⊗[k] C) ≃ₐ[J] (J ⊗[k] C))).trans (algebraTensorBaseChangeEquiv J (A ⊗[k] B) C)

set_option maxHeartbeats 850000 in
/-- The inverse inserts the coefficient on the first factor and the unit on the other two. -/
theorem tripleTensorBaseChangeEquiv_symm_tmul (a : J) (x : A) (y : B) (z : C) :
    (tripleTensorBaseChangeEquiv k J A B C).symm (a ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (((a ⊗ₜ[k] x) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] y)) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] z)) := by
  let e := algebraTensorBaseChangeEquiv (k := k) J A B
  let f := algebraTensorBaseChangeEquiv (k := k) J (A ⊗[k] B) C
  change (Algebra.TensorProduct.congr e (AlgEquiv.refl : (J ⊗[k] C) ≃ₐ[J] _)).symm
    (f.symm (a ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) = _
  rw [show f.symm (a ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    (a ⊗ₜ[k] (x ⊗ₜ[k] y)) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] z) from
      algebraTensorBaseChangeEquiv_symm_tmul J (A ⊗[k] B) C a (x ⊗ₜ[k] y) z]
  apply (Algebra.TensorProduct.congr e (AlgEquiv.refl : (J ⊗[k] C) ≃ₐ[J] _)).injective
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  have h : e ((a ⊗ₜ[k] x) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] y)) = a ⊗ₜ[k] (x ⊗ₜ[k] y) := by
    have h₀ : e.symm (a ⊗ₜ[k] (x ⊗ₜ[k] y)) = (a ⊗ₜ[k] x) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] y) :=
      algebraTensorBaseChangeEquiv_symm_tmul J A B a x y
    exact (congrArg e h₀).symm.trans (e.apply_symm_apply _)
  exact congrArg (fun w : J ⊗[k] (A ⊗[k] B) => w ⊗ₜ[J] ((1 : J) ⊗ₜ[k] z)) h.symm

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The change-of-coefficients comparison commutes with the literal
homomorphism in the middle factor of the Gauss chart. -/
theorem tripleTensorBaseChangeEquiv_middleMap {D : Type*} [CommRing D] [Algebra k D]
    (i : B →ₐ[k] D) :
    let m := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)
    let iΩ := Algebra.TensorProduct.map (AlgHom.id J J) i
    let mΩ := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id J (J ⊗[k] A)) iΩ)
      (AlgHom.id J (J ⊗[k] C))
    (tripleTensorBaseChangeEquiv k J A D C).toAlgHom.comp mΩ =
      (Algebra.TensorProduct.map (AlgHom.id J J) m).comp (tripleTensorBaseChangeEquiv k J A B C).toAlgHom := by
  intro m iΩ mΩ
  let e := tripleTensorBaseChangeEquiv k J A B C
  let f := tripleTensorBaseChangeEquiv k J A D C
  let b := Algebra.TensorProduct.map (AlgHom.id J J) m
  have h : mΩ.comp e.symm.toAlgHom = f.symm.toAlgHom.comp b := by
    apply Algebra.TensorProduct.ext'
    intro a v
    change (mΩ.comp e.symm.toAlgHom) (a ⊗ₜ[k] v) = (f.symm.toAlgHom.comp b) (a ⊗ₜ[k] v)
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x c =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y =>
        change mΩ (e.symm (a ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] c))) =
          f.symm (b (a ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] c)))
        simp only [e, f, b, m, mΩ, iΩ, tripleTensorBaseChangeEquiv_symm_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  apply AlgHom.ext
  intro x
  have hx := congrArg f (AlgHom.congr_fun h (e x))
  change f (mΩ (e.symm (e x))) = f (f.symm (b (e x))) at hx
  simpa only [e.symm_apply_apply, f.apply_symm_apply] using hx

end EValuesFactorization
