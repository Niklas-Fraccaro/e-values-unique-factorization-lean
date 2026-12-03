import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.TensorProduct.Basic

/-! Scalar extension carries a polynomial variable to the same polynomial variable. -/

noncomputable section

open scoped TensorProduct Polynomial

namespace EValuesFactorization

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

local notation "T" => A ⊗[R] B
local notation "Q" => A ⊗[R] B[X]

private def polynomialTensorRightMap : Q →ₐ[A] T[X] :=
  Algebra.TensorProduct.lift (Algebra.ofId A T[X])
    (Polynomial.mapAlgHom (Algebra.TensorProduct.includeRight : B →ₐ[R] T))
    (fun _ _ => Commute.all _ _)

private theorem polynomialTensorRightMap_tmul_C (a : A) (b : B) :
    polynomialTensorRightMap (a ⊗ₜ[R] Polynomial.C b) = Polynomial.C (a ⊗ₜ[R] b) := by
  rw [polynomialTensorRightMap, Algebra.TensorProduct.lift_tmul]
  change Polynomial.C (a ⊗ₜ[R] (1 : B)) *
    (Polynomial.C b).map (Algebra.TensorProduct.includeRight : B →ₐ[R] T).toRingHom = _
  rw [Polynomial.map_C, ← Polynomial.C_mul]
  congr 1
  change (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem polynomialTensorRightMap_one_tmul_X :
    polynomialTensorRightMap ((1 : A) ⊗ₜ[R] (Polynomial.X : B[X])) = (Polynomial.X : T[X]) := by
  rw [polynomialTensorRightMap, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact Polynomial.map_X _

set_option maxHeartbeats 850000 in
/-- The polynomial factor of a tensor product can be taken outside the
tensor product, with its variable unchanged. -/
def polynomialTensorRightEquiv : Q ≃ₐ[A] T[X] := by
  let c : B →ₐ[R] B[X] := IsScalarTower.toAlgHom R B B[X]
  let j : T →ₐ[A] Q := Algebra.TensorProduct.map (AlgHom.id A A) c
  let x : Q := (1 : A) ⊗ₜ[R] Polynomial.X
  let g : T[X] →ₐ[A] Q := Polynomial.eval₂AlgHom' j x (fun _ => Commute.all _ _)
  let f : Q →ₐ[A] T[X] := polynomialTensorRightMap
  let r' : B[X] →ₐ[R] Q := Algebra.TensorProduct.includeRight
  have hgC (t : T) : g (Polynomial.C t) = j t := Polynomial.eval₂_C j.toRingHom x
  have hgX : g Polynomial.X = x := Polynomial.eval₂_X j.toRingHom x
  have hf_C (a : A) (b : B) : f (a ⊗ₜ[R] Polynomial.C b) = Polynomial.C (a ⊗ₜ[R] b) :=
    polynomialTensorRightMap_tmul_C a b
  have hf_X : f x = Polynomial.X := polynomialTensorRightMap_one_tmul_X
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext
    · intro t
      change f (g (Polynomial.C t)) = Polynomial.C t
      rw [hgC]
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, Polynomial.C_0]
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b =>
        rw [show j (a ⊗ₜ[R] b) = a ⊗ₜ[R] Polynomial.C b from rfl, hf_C]
    · change f (g Polynomial.X) = Polynomial.X
      rw [hgX, hf_X]
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      exact (g.comp f).commutes a
    · apply AlgHom.coe_ringHom_injective
      apply Polynomial.ringHom_ext
      · intro b
        change g (f ((1 : A) ⊗ₜ[R] Polynomial.C b)) = r' (Polynomial.C b)
        rw [hf_C, hgC]
        rfl
      · change g (f x) = x
        rw [hf_X, hgX]

@[simp] theorem polynomialTensorRightEquiv_tmul_C (a : A) (b : B) :
    polynomialTensorRightEquiv (a ⊗ₜ[R] Polynomial.C b) = Polynomial.C (a ⊗ₜ[R] b) :=
  polynomialTensorRightMap_tmul_C a b

@[simp] theorem polynomialTensorRightEquiv_one_tmul_X :
    polynomialTensorRightEquiv ((1 : A) ⊗ₜ[R] (Polynomial.X : B[X])) = (Polynomial.X : T[X]) :=
  polynomialTensorRightMap_one_tmul_X

theorem polynomialTensorRightEquiv_tmul (a : A) (p : B[X]) :
    polynomialTensorRightEquiv (a ⊗ₜ[R] p) =
      Polynomial.C (a ⊗ₜ[R] (1 : B)) *
        p.map (Algebra.TensorProduct.includeRight : B →ₐ[R] T).toRingHom := by
  change polynomialTensorRightMap (a ⊗ₜ[R] p) = _
  rw [polynomialTensorRightMap, Algebra.TensorProduct.lift_tmul]
  rfl

end EValuesFactorization
