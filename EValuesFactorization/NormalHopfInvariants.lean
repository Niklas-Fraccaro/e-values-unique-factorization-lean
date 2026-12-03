import EValuesFactorization.TensorEqualizerFactors
import WideE.GaloisKernelReduction
import WideE.HopfSubalgebra

/-! Invariants under a normal subgroup inherit the ambient Hopf operations. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k H N : Type u} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing N] [HopfAlgebra k N]

/-- Right translation restricted to a closed subgroup. -/
def restrictedHopfCoaction (t : H →ₐc[k] N) : H →ₐ[k] H ⊗[k] N :=
  (Algebra.TensorProduct.map (AlgHom.id k H) (t : H →ₐ[k] N)).comp (Bialgebra.comulAlgHom k H)

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

private theorem tensorPoint_reconstruct (e : A ⊗[k] B →ₐ[k] C) :
    tensorPoint (e.comp Algebra.TensorProduct.includeLeft) (e.comp Algebra.TensorProduct.includeRight) = e := by
  apply Algebra.TensorProduct.ext'
  intro x y
  rw [tensorPoint_tmul]
  change e (x ⊗ₜ[k] (1 : B)) * e ((1 : A) ⊗ₜ[k] y) = e (x ⊗ₜ[k] y)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem tensorMap_eq_tensorPoint (f : A →ₐ[k] C) (g : B →ₐ[k] D) :
    Algebra.TensorProduct.map f g =
      tensorPoint (Algebra.TensorProduct.includeLeft.comp f) (Algebra.TensorProduct.includeRight.comp g) := by
  apply Algebra.TensorProduct.ext'
  intro x y
  rw [Algebra.TensorProduct.map_tmul, tensorPoint_tmul]
  change f x ⊗ₜ[k] g y = (f x ⊗ₜ[k] (1 : D)) * ((1 : C) ⊗ₜ[k] g y)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem mul_restrictedCoaction (t : H →ₐc[k] N) (p : H →ₐ[k] A) (v : N →ₐ[k] A) :
    hopfPointMul p (v.comp (t : H →ₐ[k] N)) = (tensorPoint p v).comp (restrictedHopfCoaction t) := by
  have h : tensorPoint p (v.comp (t : H →ₐ[k] N)) =
      (tensorPoint p v).comp (Algebra.TensorProduct.map (AlgHom.id k H) (t : H →ₐ[k] N)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [tensorPoint_tmul, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [hopfPointMul, restrictedHopfCoaction, h, AlgHom.comp_assoc]

/-- Being fixed by the subgroup coaction can be checked on its points over
all coefficient algebras. -/
theorem restrictedHopfCoaction_fixed_iff (t : H →ₐc[k] N) (x : H) :
    restrictedHopfCoaction t x = x ⊗ₜ[k] (1 : N) ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (p : H →ₐ[k] R) (v : N →ₐ[k] R),
        hopfPointMul p (v.comp (t : H →ₐ[k] N)) x = p x := by
  constructor
  · intro hx R _ _ p v
    rw [mul_restrictedCoaction, AlgHom.comp_apply, hx, tensorPoint_tmul, map_one, mul_one]
  · intro h
    let R := H ⊗[k] N
    let p : H →ₐ[k] R := Algebra.TensorProduct.includeLeft
    let v : N →ₐ[k] R := Algebra.TensorProduct.includeRight
    have hId : tensorPoint p v = AlgHom.id k R :=
      tensorPoint_reconstruct (AlgHom.id k R)
    have hp := h R p v
    rw [mul_restrictedCoaction, hId, AlgHom.id_comp] at hp
    exact hp

set_option maxHeartbeats 2600000 in
/-- The coordinate invariants of a subgroup normal over all coefficient
algebras form a Hopf subalgebra of the original coordinate algebra. -/
theorem isHopfSubalgebra_of_normalInvariants
    (t : H →ₐc[k] N) (S : Subalgebra k H)
    (hS : ∀ x : H, x ∈ S ↔ restrictedHopfCoaction t x = x ⊗ₜ[k] (1 : N))
    (hNormal : ∀ (R : Type u) [CommRing R] [Algebra k R],
      letI : Group (H →ₐ[k] R) := hopfPointGroup
      ∀ (p : H →ₐ[k] R) (u : N →ₐ[k] R), ∃ v : N →ₐ[k] R,
        p * (u.comp (t : H →ₐ[k] N)) * p⁻¹ = v.comp (t : H →ₐ[k] N)) :
    IsHopfSubalgebra S := by
  let Δ := Bialgebra.comulAlgHom k H
  let ρ := restrictedHopfCoaction t
  let i : H →ₐ[k] H ⊗[k] N := Algebra.TensorProduct.includeLeft
  let F := ρ.toLinearMap - i.toLinearMap
  have hK : LinearMap.ker F = S.toSubmodule := Submodule.ext fun x => by
    change ρ x - i x = 0 ↔ x ∈ S
    exact sub_eq_zero.trans (hS x).symm
  refine ⟨?_, ?_⟩
  · intro x
    have hFix := (restrictedHopfCoaction_fixed_iff t x.val).mp ((hS x.val).mp x.prop)
    have hLeft : Algebra.TensorProduct.map ρ (AlgHom.id k H) (Δ x.val) =
        Algebra.TensorProduct.map i (AlgHom.id k H) (Δ x.val) := by
      let R := (H ⊗[k] N) ⊗[k] H
      let e : H ⊗[k] N →ₐ[k] R := Algebra.TensorProduct.includeLeft
      let p : H →ₐ[k] R := e.comp i
      let q : H →ₐ[k] R := Algebra.TensorProduct.includeRight
      let u : N →ₐ[k] R := e.comp Algebra.TensorProduct.includeRight
      letI : Group (H →ₐ[k] R) := hopfPointGroup
      have hShift : p * (u.comp (t : H →ₐ[k] N)) = e.comp ρ := by
        change hopfPointMul p (u.comp (t : H →ₐ[k] N)) = _
        rw [mul_restrictedCoaction, show tensorPoint p u = e from tensorPoint_reconstruct e]
      obtain ⟨v, hv⟩ := hNormal R q⁻¹ u
      rw [inv_inv] at hv
      simp only [tensorMap_eq_tensorPoint, AlgHom.comp_id]
      change ((e.comp ρ) * q) x.val = (p * q) x.val
      let n := u.comp (t : H →ₐ[k] N)
      have hMove : q * (q⁻¹ * n * q) = n * q := by
        simp only [← mul_assoc, mul_inv_cancel, one_mul]
      have hMultiply : (p * n) * q = (p * q) * (q⁻¹ * n * q) := by
        rw [mul_assoc p q, hMove, mul_assoc]
      rw [← hShift, hMultiply, hv]
      exact hFix R (p * q) v
    have hRight : Algebra.TensorProduct.map (AlgHom.id k H) ρ (Δ x.val) =
        Algebra.TensorProduct.map (AlgHom.id k H) i (Δ x.val) := by
      let R := H ⊗[k] (H ⊗[k] N)
      let e : H ⊗[k] N →ₐ[k] R := Algebra.TensorProduct.includeRight
      let p : H →ₐ[k] R := Algebra.TensorProduct.includeLeft
      let q : H →ₐ[k] R := e.comp i
      let u : N →ₐ[k] R := e.comp Algebra.TensorProduct.includeRight
      letI : Group (H →ₐ[k] R) := hopfPointGroup
      have hShift : q * (u.comp (t : H →ₐ[k] N)) = e.comp ρ := by
        change hopfPointMul q (u.comp (t : H →ₐ[k] N)) = _
        rw [mul_restrictedCoaction, show tensorPoint q u = e from tensorPoint_reconstruct e]
      simp only [tensorMap_eq_tensorPoint, AlgHom.comp_id]
      change (p * (e.comp ρ)) x.val = (p * q) x.val
      rw [← hShift, ← mul_assoc]
      exact hFix R (p * q) u
    have hR : F.rTensor H (Δ x.val) = 0 := by
      change (ρ.toLinearMap - i.toLinearMap).rTensor H (Δ x.val) = 0
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
      exact hLeft
    have hL : F.lTensor H (Δ x.val) = 0 := by
      change (ρ.toLinearMap - i.toLinearMap).lTensor H (Δ x.val) = 0
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
      exact hRight
    exact exists_tensor_of_two_equalizer_conditions S.toSubmodule F hK hR hL
  · intro x
    have hFix := (restrictedHopfCoaction_fixed_iff t x.val).mp ((hS x.val).mp x.prop)
    apply (hS _).mpr
    apply (restrictedHopfCoaction_fixed_iff t _).mpr
    intro R _ _ p u
    letI : Group (H →ₐ[k] R) := hopfPointGroup
    letI : Group (N →ₐ[k] R) := hopfPointGroup
    let v : H →ₐ[k] R := u.comp (t : H →ₐ[k] N)
    have hInv : v⁻¹ = (u⁻¹).comp (t : H →ₐ[k] N) :=
      ((hopfPointPrecompose (A := R) t).map_inv u).symm
    obtain ⟨w, hw⟩ := hNormal R p u⁻¹
    change p * ((u⁻¹).comp (t : H →ₐ[k] N)) * p⁻¹ = _ at hw
    rw [← hInv] at hw
    change (p * v)⁻¹ x.val = p⁻¹ x.val
    have hMultiply : (p * v)⁻¹ = p⁻¹ * (p * v⁻¹ * p⁻¹) :=
      (mul_inv_rev p v).trans (by simp only [← mul_assoc, inv_mul_cancel, one_mul])
    rw [hMultiply, hw]
    exact hFix R p⁻¹ w

end

end EValuesFactorization
