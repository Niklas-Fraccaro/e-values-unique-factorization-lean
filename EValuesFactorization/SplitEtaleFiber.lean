import EValuesFactorization.EtaleScalarMorphisms
import EValuesFactorization.EtaleSplitMorphisms

/-! Reconstructing split algebras and comparing their maps using the augmented fiber. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {k A D : Type} [Field k] [CommRing A] [Algebra k A] [CommRing D] [Algebra A D]
  (r : A →ₐ[k] k) {I : Type} [Finite I] (e : D ≃ₐ[A] (I → A))

/-- The fiber of a split algebra is split with the same component index type. -/
def splitEtaleFiberEquiv :
    letI : Algebra A k := r.toRingHom.toAlgebra
    k ⊗[A] D ≃ₐ[k] (I → k) := by
  classical
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Fintype I := Fintype.ofFinite I
  exact ((Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) e).trans
    (Algebra.TensorProduct.piRight A k k (fun _ : I => A))).trans
    (AlgEquiv.piCongrRight (fun _ : I => Algebra.TensorProduct.rid A k k))

theorem splitEtaleFiberEquiv_one (d : D) (i : I) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    splitEtaleFiberEquiv r e ((1 : k) ⊗ₜ[A] d) i = r (e d i) := by
  classical
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Fintype I := Fintype.ofFinite I
  change Algebra.TensorProduct.rid A k k
    (Algebra.TensorProduct.piRight A k k (fun _ : I => A)
      (Algebra.TensorProduct.map (AlgHom.id k k) e.toAlgHom ((1 : k) ⊗ₜ[A] d)) i) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.piRight_tmul]
  change (algebraMap A k (e d i)) * 1 = _
  exact mul_one _

/-- A split algebra is recovered by extending its augmented fiber back to its base. -/
def splitEtaleModelFromFiber :
    letI : Algebra A k := r.toRingHom.toAlgebra
    A ⊗[k] (k ⊗[A] D) ≃ₐ[A] D := by
  classical
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Fintype I := Fintype.ofFinite I
  exact (((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (splitEtaleFiberEquiv r e)).trans
    (Algebra.TensorProduct.piRight k A A (fun _ : I => k))).trans
    (AlgEquiv.piCongrRight (fun _ : I => Algebra.TensorProduct.rid k A A))).trans e.symm

private theorem splitEtaleModelFromFiber_tmul (a : A) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    ∀ c : k ⊗[A] D, ∀ i : I,
      e (splitEtaleModelFromFiber r e (a ⊗ₜ[k] c)) i =
        a * algebraMap k A (splitEtaleFiberEquiv r e c i) := by
  classical
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Fintype I := Fintype.ofFinite I
  intro c i
  change e (e.symm ((AlgEquiv.piCongrRight (fun _ : I => Algebra.TensorProduct.rid k A A))
    (Algebra.TensorProduct.piRight k A A (fun _ : I => k)
      (Algebra.TensorProduct.map (AlgHom.id A A) (splitEtaleFiberEquiv r e).toAlgHom (a ⊗ₜ[k] c))))) i = _
  rw [e.apply_symm_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.piRight_tmul, AlgEquiv.piCongrRight_apply,
    Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  rfl

/-- The recovered split model gives the original evaluation on its fiber. -/
theorem splitEtaleModelFromFiber_evaluation :
    letI : Algebra A k := r.toRingHom.toAlgebra
    ∀ x : A ⊗[k] (k ⊗[A] D),
      (1 : k) ⊗ₜ[A] (splitEtaleModelFromFiber r e x) = scalarTensorFiber r (k ⊗[A] D) x := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    apply (splitEtaleFiberEquiv r e).injective
    funext i
    rw [splitEtaleFiberEquiv_one, splitEtaleModelFromFiber_tmul, map_mul, r.commutes,
      scalarTensorFiber_tmul, map_smul]
    rfl
  | add x y hx hy =>
    rw [map_add, TensorProduct.tmul_add, map_add, hx, hy]

/-- Reconstruct a split algebra using any chosen model of its evaluated fiber. -/
def splitEtaleModelOfFiberEquiv {C : Type} [CommRing C] [Algebra k C] :
    letI : Algebra A k := r.toRingHom.toAlgebra
    (C ≃ₐ[k] k ⊗[A] D) → (A ⊗[k] C ≃ₐ[A] D) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  intro j
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) j).trans (splitEtaleModelFromFiber r e)

theorem splitEtaleModelOfFiberEquiv_evaluation {C : Type} [CommRing C] [Algebra k C] :
    letI : Algebra A k := r.toRingHom.toAlgebra
    ∀ (j : C ≃ₐ[k] k ⊗[A] D) (x : A ⊗[k] C),
      (1 : k) ⊗ₜ[A] splitEtaleModelOfFiberEquiv r e j x = j (scalarTensorFiber r C x) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  intro j x
  change (1 : k) ⊗ₜ[A] splitEtaleModelFromFiber r e
    (Algebra.TensorProduct.map (AlgHom.id A A) j.toAlgHom x) = _
  rw [splitEtaleModelFromFiber_evaluation]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_algHom,
      scalarTensorFiber_tmul, scalarTensorFiber_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Evaluation at the fiber determines a map between two split algebras
over an integral base. -/
theorem splitEtale_algHom_eq_of_same_fiber [IsDomain A]
    {C : Type} [CommRing C] [Algebra A C] {J : Type} [Finite J]
    (e : D ≃ₐ[A] (I → A)) (e' : C ≃ₐ[A] (J → A)) (f g : D →ₐ[A] C)
    (h : letI : Algebra A k := r.toRingHom.toAlgebra
      ∀ d : D, ((1 : k) ⊗ₜ[A] f d) = ((1 : k) ⊗ₜ[A] g d)) : f = g := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  let F := e'.toAlgHom.comp (f.comp e.symm.toAlgHom)
  let G := e'.toAlgHom.comp (g.comp e.symm.toAlgHom)
  have he : F = G := splitAlgHom_eq_of_same_evaluation r F G fun x j => by
    have h' := congrArg (fun y => splitEtaleFiberEquiv r e' y j) (h (e.symm x))
    simpa only [F, G, AlgHom.comp_apply, AlgEquiv.coe_algHom, splitEtaleFiberEquiv_one] using h'
  apply AlgHom.ext
  intro d
  apply e'.injective
  have he' := AlgHom.congr_fun he (e d)
  simpa only [F, G, AlgHom.comp_apply, AlgEquiv.coe_algHom, e.symm_apply_apply] using he'

end

end EValuesFactorization
