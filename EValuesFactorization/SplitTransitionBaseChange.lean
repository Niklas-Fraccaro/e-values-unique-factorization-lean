import Mathlib.RingTheory.TensorProduct.Basic

/-! The two parts of a split coordinate inclusion after base change. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local instance algebraSmulCommClass {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] : SMulCommClass R S A where
  smul_comm _ _ _ := by simp only [Algebra.smul_def]; ac_rfl

section MixedAssociator

variable {k X N V D : Type} [CommRing k] [CommRing X] [CommRing N] [CommRing V] [CommRing D]
  [Algebra k X] [Algebra k N] [Algebra k V] [Algebra k D]
  [Algebra X N] [Algebra X V] [IsScalarTower k X N] [IsScalarTower k X V]

private def mixedTensorAssoc : N ⊗[X] (V ⊗[k] D) ≃+* (N ⊗[X] V) ⊗[k] D :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : N ≃ₐ[X] N)
    (Algebra.TensorProduct.cancelBaseChange k X X V D).symm).trans
    ((Algebra.TensorProduct.assoc X N V (X ⊗[k] D)).symm.trans
      (Algebra.TensorProduct.cancelBaseChange k X X (N ⊗[X] V) D))).toRingEquiv

end MixedAssociator

section SplitTransition

variable {k A B C D N : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing N]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D] [Algebra k N]
  [Algebra A B] [Algebra A N] [IsScalarTower k A B] [IsScalarTower k A N]
  [Algebra (A ⊗[k] C) N] [IsScalarTower A (A ⊗[k] C) N]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Base change along an inclusion with independent new coordinates separates the coefficient
extension from adjoining the new coordinates. -/
def splitTransitionBaseChangeEquiv :
    let X := A ⊗[k] C
    let Y := B ⊗[k] (C ⊗[k] D)
    let f : X →ₐ[k] Y := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B)
      Algebra.TensorProduct.includeLeft
    letI : Algebra X Y := f.toRingHom.toAlgebra
    N ⊗[X] Y ≃+* (N ⊗[A] B) ⊗[k] D := by
  let X := A ⊗[k] C
  let Y := B ⊗[k] (C ⊗[k] D)
  let j : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let f : X →ₐ[k] Y := Algebra.TensorProduct.map j Algebra.TensorProduct.includeLeft
  letI : Algebra X Y := f.toRingHom.toAlgebra
  letI : IsScalarTower k X N := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k A N x, IsScalarTower.algebraMap_apply k A X x,
      ← IsScalarTower.algebraMap_apply A X N]
  let V := X ⊗[A] B
  let e₀ : V ≃ₐ[k] B ⊗[k] C :=
    ((Algebra.TensorProduct.comm A X B).restrictScalars k).trans
      ((Algebra.TensorProduct.cancelBaseChange k A B B C).restrictScalars k)
  let e₁ : V ⊗[k] D ≃ₐ[k] Y :=
    (Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : D ≃ₐ[k] D)).trans (Algebra.TensorProduct.assoc k B C D)
  have hcomm : ∀ x : X, e₁ (algebraMap X (V ⊗[k] D) x) = f x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change e₁ (((a ⊗ₜ[k] c) ⊗ₜ[A] (1 : B)) ⊗ₜ[k] (1 : D)) = _
      have he : e₀ ((a ⊗ₜ[k] c) ⊗ₜ[A] (1 : B)) = j a ⊗ₜ[k] c := by
        change Algebra.TensorProduct.cancelBaseChange k A B B C ((1 : B) ⊗ₜ[A] (a ⊗ₜ[k] c)) = _
        rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
        rfl
      change Algebra.TensorProduct.assoc k B C D
        (Algebra.TensorProduct.map e₀.toAlgHom (AlgHom.id k D) (((a ⊗ₜ[k] c) ⊗ₜ[A] 1) ⊗ₜ[k] 1)) = f (a ⊗ₜ[k] c)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change Algebra.TensorProduct.assoc k B C D (e₀ (((a ⊗ₜ[k] c) : X) ⊗ₜ[A] 1) ⊗ₜ[k] 1) = _
      rw [he, Algebra.TensorProduct.assoc_tmul]
      exact (Algebra.TensorProduct.map_tmul j (Algebra.TensorProduct.includeLeft (R := k) (A := C) (B := D)) a c).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  let eY : V ⊗[k] D ≃ₐ[X] Y := { e₁.toRingEquiv with commutes' := hcomm }
  letI : IsScalarTower k X V := TensorProduct.isScalarTower_left
  let eA := mixedTensorAssoc (k := k) (X := X) (N := N) (V := V) (D := D)
  let eN : (N ⊗[X] V) ≃ₐ[N] N ⊗[A] B := Algebra.TensorProduct.cancelBaseChange A X N N B
  let eFirst := Algebra.TensorProduct.congr (AlgEquiv.refl : N ≃ₐ[X] N) eY.symm
  let eLast := Algebra.TensorProduct.congr (eN.restrictScalars k) (AlgEquiv.refl : D ≃ₐ[k] D)
  exact eFirst.toRingEquiv.trans (eA.trans eLast.toRingEquiv)

end SplitTransition

end

end EValuesFactorization
