import Mathlib.RingTheory.TensorProduct.Quotient

/-! Quotients after changing the coefficient algebra. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

set_option maxHeartbeats 950000 in
/-- Quotienting the right factor of a tensor algebra is equivalent to
quotienting the tensor algebra by the image of the ideal. -/
theorem exists_tensorRightIdealQuotientEquiv
    {R B X : Type*} [CommRing R] [CommRing B] [CommRing X] [Algebra R B] [Algebra R X]
    (I : Ideal X) :
    let T := B ⊗[R] X
    let J := I.map (Algebra.TensorProduct.includeRight : X →ₐ[R] T).toRingHom
    ∃ e : (T ⧸ J) ≃ₐ[B] (B ⊗[R] (X ⧸ I)),
      ∀ (b : B) (x : X), e (Ideal.Quotient.mk J (b ⊗ₜ[R] x)) = b ⊗ₜ[R] Ideal.Quotient.mk I x := by
  let T := B ⊗[R] X
  let Q := X ⧸ I
  let i : X →ₐ[R] T := Algebra.TensorProduct.includeRight
  let J := I.map i.toRingHom
  letI : Algebra X T := Algebra.TensorProduct.rightAlgebra
  let swap : T ≃ₐ[X] (X ⊗[R] B) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R B X).toRingEquiv) fun _ => rfl
  let f : (T ⧸ J) ≃+* (B ⊗[R] Q) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T I).toRingEquiv.trans
      ((Algebra.TensorProduct.comm X T Q).toRingEquiv.trans
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[X] Q) swap).toRingEquiv.trans
          ((Algebra.TensorProduct.cancelBaseChange R X Q Q B).toRingEquiv.trans
            (Algebra.TensorProduct.comm R Q B).toRingEquiv)))
  have hf (b : B) (x : X) :
      f (Ideal.Quotient.mk J (b ⊗ₜ[R] x)) = b ⊗ₜ[R] Ideal.Quotient.mk I x := by
    simp only [f, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv',
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change (Algebra.TensorProduct.comm R Q B)
      ((Algebra.TensorProduct.cancelBaseChange R X Q Q B) ((1 : Q) ⊗ₜ[X] (x ⊗ₜ[R] b))) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul,
      Algebra.smul_def, mul_one]
    rfl
  let e : (T ⧸ J) ≃ₐ[B] (B ⊗[R] Q) := AlgEquiv.ofRingEquiv (f := f) fun b => by
    change f (Ideal.Quotient.mk J (b ⊗ₜ[R] (1 : X))) = b ⊗ₜ[R] (1 : Q)
    rw [hf, map_one]
  exact ⟨e, hf⟩

end

end EValuesFactorization
