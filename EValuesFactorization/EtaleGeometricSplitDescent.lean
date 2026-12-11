import EValuesFactorization.EtaleFiniteGaloisCoefficients
import EValuesFactorization.EtaleSplitGaloisDescent

/-! Descent from a geometric splitting to the fiber over the original coefficient field. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

variable {k E A D : Type} [Field k] [Field E] [Algebra k E] [CommRing A] [Algebra k A]
  [CommRing D] [Algebra A D] [Algebra k D] [IsScalarTower k A D]

local instance (priority := 100) geometricTensorRightAlgebra : Algebra A (E ⊗[k] A) :=
  Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

private theorem tensorPi_algebraMap (I : Type) [Fintype I] [DecidableEq I] (t : E ⊗[k] A) :
    Algebra.TensorProduct.piRight k E E (fun _ : I => A)
      (Algebra.TensorProduct.map (AlgHom.id E E) (IsScalarTower.toAlgHom k A (I → A)) t) =
        algebraMap (E ⊗[k] A) (I → E ⊗[k] A) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l a =>
    funext i
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.piRight_tmul]
    rfl

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A geometrically split algebra over an integral augmented base is obtained
from its fiber at the augmentation. The coefficient extension can be infinite. -/
theorem nonempty_scalarModelFromFiber_of_geometric_split
    [IsGalois k E] [IsDomain (E ⊗[k] A)] [Algebra.FiniteType k A] [Module.Finite A D]
    (r : A →ₐ[k] k) {I : Type} [Finite I]
    (e : (E ⊗[k] A) ⊗[A] D ≃ₐ[E ⊗[k] A] (I → E ⊗[k] A)) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    Nonempty (A ⊗[k] (k ⊗[A] D) ≃ₐ[A] D) := by
  classical
  let T := E ⊗[k] A
  letI : Fintype I := Fintype.ofFinite I
  letI : Algebra.FiniteType k D := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A D)
  letI : Algebra.FiniteType k (I → A) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A (I → A))
  letI : Algebra E (T ⊗[A] D) := tensorBaseChangeFieldAlgebra
  let eL : T ⊗[A] D ≃ₐ[E] (I → T) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun s => e.commutes (algebraMap E T s)
  let j : T ⊗[A] D ≃ₐ[E] E ⊗[k] D := tensorBaseChangeSwap
  let b := IsScalarTower.toAlgHom k A D
  let c := IsScalarTower.toAlgHom k A (I → A)
  let p := Algebra.TensorProduct.piRight k E E (fun _ : I => A)
  let u := (j.symm.trans eL).trans p.symm
  have hu (a : A) : u ((1 : E) ⊗ₜ[k] b a) = (1 : E) ⊗ₜ[k] c a := by
    apply p.injective
    change p (p.symm (eL (j.symm ((1 : E) ⊗ₜ[k] b a)))) = p ((1 : E) ⊗ₜ[k] c a)
    rw [p.apply_symm_apply]
    let t : T := (1 : E) ⊗ₜ[k] a
    have h₁ : j (algebraMap T (T ⊗[A] D) t) = (1 : E) ⊗ₜ[k] b a :=
      tensorBaseChangeSwap_algebraMap t
    have h₂ : p ((1 : E) ⊗ₜ[k] c a) = algebraMap T (I → T) t := tensorPi_algebraMap I t
    rw [← h₁, j.symm_apply_apply, h₂]
    exact e.commutes t
  obtain ⟨F, v, hv⟩ := exists_finiteGaloisTensor_algEquiv_over_base b c u hu
  let U := F ⊗[k] A
  let i : U →ₐ[k] T := finiteGaloisTensorInclusion F
  have hi : Function.Injective i := finiteGaloisTensorInclusion_injective F
  letI : Nontrivial U := ⟨0, 1, fun h => zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg i h)⟩
  letI : NoZeroDivisors U := ⟨fun h => by
    have h' := congrArg i h
    rw [map_mul, map_zero] at h'
    exact (mul_eq_zero.mp h').imp (fun h => hi (h.trans (map_zero i).symm))
      (fun h => hi (h.trans (map_zero i).symm))⟩
  letI : IsDomain U := NoZeroDivisors.to_isDomain U
  letI : Algebra A U := Algebra.TensorProduct.rightAlgebra
  letI : Algebra F (U ⊗[A] D) := tensorBaseChangeFieldAlgebra
  let j' : U ⊗[A] D ≃ₐ[F] F ⊗[k] D := tensorBaseChangeSwap
  let p' := Algebra.TensorProduct.piRight k F F (fun _ : I => A)
  let e' : U ⊗[A] D ≃ₐ[U] (I → U) :=
    AlgEquiv.ofRingEquiv (f := ((j'.trans v).trans p').toRingEquiv) fun t => by
      change p' (v (j' (algebraMap U (U ⊗[A] D) t))) = algebraMap U (I → U) t
      have h₁ : j' (algebraMap U (U ⊗[A] D) t) = Algebra.TensorProduct.map (AlgHom.id F F) b t :=
        tensorBaseChangeSwap_algebraMap t
      rw [h₁, hv]
      exact tensorPi_algebraMap I t
  exact nonempty_scalarModelFromFiber_of_galois_split (L := F) r e'

end

end EValuesFactorization
