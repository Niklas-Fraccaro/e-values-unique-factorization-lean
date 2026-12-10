import Mathlib.RingTheory.TensorProduct.Basic

/-! Transporting a tensor product along isomorphisms of its base and right factor. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {R S B C D : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R B] [Algebra S B] [Algebra R C] [Algebra S D]

private def tensorProduct_mapBase (e : R →+* S) (f : C →+* D)
    (hB : ∀ x : R, algebraMap S B (e x) = algebraMap R B x)
    (hf : ∀ x : R, f (algebraMap R C x) = algebraMap S D (e x)) :
    B ⊗[R] C →ₐ[B] B ⊗[S] D := by
  let Y := B ⊗[S] D
  letI : Algebra R Y := ((algebraMap B Y).comp (algebraMap R B)).toAlgebra
  letI : IsScalarTower R B Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : D →ₐ[S] Y := Algebra.TensorProduct.includeRight
  let j : C →ₐ[R] Y :=
    { i.toRingHom.comp f with commutes' := fun x =>
        (congrArg i (hf x)).trans ((i.commutes (e x)).trans
          ((IsScalarTower.algebraMap_apply S B Y (e x)).trans (congrArg (algebraMap B Y) (hB x)))) }
  exact Algebra.TensorProduct.lift (Algebra.ofId B Y) j (fun _ _ => Commute.all _ _)

private theorem tensorProduct_mapBase_tmul (e : R →+* S) (f : C →+* D)
    (hB : ∀ x : R, algebraMap S B (e x) = algebraMap R B x)
    (hf : ∀ x : R, f (algebraMap R C x) = algebraMap S D (e x)) (x : B) (y : C) :
    tensorProduct_mapBase e f hB hf (x ⊗ₜ[R] y) = x ⊗ₜ[S] f y := by
  let Y := B ⊗[S] D
  letI : Algebra R Y := ((algebraMap B Y).comp (algebraMap R B)).toAlgebra
  letI : IsScalarTower R B Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold tensorProduct_mapBase
  rw [Algebra.TensorProduct.lift_tmul]
  change (x ⊗ₜ[S] (1 : D)) * ((1 : B) ⊗ₜ[S] f y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Compatible ring isomorphisms on the base and right factor induce an isomorphism
of the tensor products over the common left factor. -/
def tensorProductEquiv_of_baseEquiv (e : R ≃+* S) (f : C ≃+* D)
    (hB : ∀ x : R, algebraMap S B (e x) = algebraMap R B x)
    (hf : ∀ x : R, f (algebraMap R C x) = algebraMap S D (e x)) :
    B ⊗[R] C ≃ₐ[B] B ⊗[S] D := by
  have hB' (y : S) : algebraMap R B (e.symm y) = algebraMap S B y := by
    rw [← hB, e.apply_symm_apply]
  have hf' (y : S) : f.symm (algebraMap S D y) = algebraMap R C (e.symm y) := by
    apply f.injective
    rw [f.apply_symm_apply, hf, e.apply_symm_apply]
  let g := tensorProduct_mapBase e.toRingHom f.toRingHom hB hf
  let g' := tensorProduct_mapBase e.symm.toRingHom f.symm.toRingHom hB' hf'
  refine AlgEquiv.ofAlgHom g g' ?_ ?_
  · apply Algebra.TensorProduct.ext'
    intro x y
    change g (g' (x ⊗ₜ[S] y)) = x ⊗ₜ[S] y
    rw [show g' (x ⊗ₜ[S] y) = x ⊗ₜ[R] f.symm y from tensorProduct_mapBase_tmul _ _ _ _ _ _,
      show g (x ⊗ₜ[R] f.symm y) = x ⊗ₜ[S] f (f.symm y) from tensorProduct_mapBase_tmul _ _ _ _ _ _,
      f.apply_symm_apply]
  · apply Algebra.TensorProduct.ext'
    intro x y
    change g' (g (x ⊗ₜ[R] y)) = x ⊗ₜ[R] y
    rw [show g (x ⊗ₜ[R] y) = x ⊗ₜ[S] f y from tensorProduct_mapBase_tmul _ _ _ _ _ _,
      show g' (x ⊗ₜ[S] f y) = x ⊗ₜ[R] f.symm (f y) from tensorProduct_mapBase_tmul _ _ _ _ _ _,
      f.symm_apply_apply]

end

end EValuesFactorization
