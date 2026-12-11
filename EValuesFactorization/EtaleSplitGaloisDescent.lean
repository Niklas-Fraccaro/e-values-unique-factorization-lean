import EValuesFactorization.EtaleBaseChangeFiber
import EValuesFactorization.EtaleGaloisDescent

/-! Descent of split algebras using a rational point of the base. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

variable {k L A D : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
  [CommRing D] [Algebra A D] [Algebra k D] [IsScalarTower k A D]

local instance (priority := 100) splitTensorRightAlgebra : Algebra A (L ⊗[k] A) :=
  Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

local notation "T" => L ⊗[k] A
local notation "D₀" => k ⊗[A] D
local notation "B" => A ⊗[k] D₀

variable (r : A →ₐ[k] k) {I : Type} [Finite I]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The extension of the scalar model obtained by evaluation at the rational point. -/
def tensorScalarModelFromFiber (e : T ⊗[A] D ≃ₐ[T] (I → T)) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    T ⊗[A] B ≃ₐ[T] T ⊗[A] D := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  exact (tensorBaseChangeScalarEquiv D₀).trans
    (splitEtaleModelOfFiberEquiv (I := I) (C := L ⊗[k] D₀) (tensorAugmentation r) e
      (tensorBaseChangeFiberEquiv r).symm)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The comparison induces the prescribed map on the evaluated fiber. -/
theorem tensorScalarModelFromFiber_evaluation (e : T ⊗[A] D ≃ₐ[T] (I → T)) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    ∀ x : T ⊗[A] B, tensorFiberEvaluation r (tensorScalarModelFromFiber r e x) =
      Algebra.TensorProduct.map (AlgHom.id L L) (scalarTensorFiber r D₀) (tensorBaseChangeSwap x) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra T L := (tensorAugmentation r).toRingHom.toAlgebra
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul l a =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul b d =>
        change tensorBaseChangeFiberEquiv r ((1 : L) ⊗ₜ[T]
          (splitEtaleModelOfFiberEquiv (tensorAugmentation r) e (tensorBaseChangeFiberEquiv r).symm
            (tensorBaseChangeScalarEquiv D₀ ((l ⊗ₜ[k] a) ⊗ₜ[A] (b ⊗ₜ[k] d))))) = _
        rw [splitEtaleModelOfFiberEquiv_evaluation, AlgEquiv.apply_symm_apply,
          tensorBaseChangeScalarEquiv_tmul, scalarTensorFiber_tmul, tensorAugmentation_tmul,
          tensorBaseChangeSwap_tmul, TensorProduct.smul_tmul', Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply]
        rw [show a • (b ⊗ₜ[k] d) = (a * b) ⊗ₜ[k] d from rfl, scalarTensorFiber_tmul]
        change ((algebraMap k L (r (a * b)) * l) * 1) ⊗ₜ[k] d = _
        rw [mul_one, ← Algebra.smul_def, TensorProduct.smul_tmul]

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The comparison prescribed by the evaluated fiber commutes with the Galois action. -/
theorem tensorScalarModelFromFiber_galois [IsDomain T] (e : T ⊗[A] D ≃ₐ[T] (I → T)) (σ : L ≃ₐ[k] L) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    ∀ x : T ⊗[A] B, tensorGaloisAction σ (tensorScalarModelFromFiber r e x) =
      tensorScalarModelFromFiber r e (tensorGaloisAction σ x) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra T L := (tensorAugmentation r).toRingHom.toAlgebra
  let ψ : T ⊗[A] B ≃ₐ[T] T ⊗[A] D := tensorScalarModelFromFiber r e
  let σB : T ⊗[A] B ≃ₐ[A] T ⊗[A] B := tensorGaloisAction σ
  let σD : T ⊗[A] D ≃ₐ[A] T ⊗[A] D := tensorGaloisAction σ
  let g : T ⊗[A] B →ₐ[T] T ⊗[A] D :=
    { σD.symm.toRingHom.comp (ψ.toRingHom.comp σB.toRingHom) with
      commutes' := fun t => by
        apply σD.injective
        change σD (σD.symm (ψ (σB (algebraMap T (T ⊗[A] B) t)))) =
          σD (algebraMap T (T ⊗[A] D) t)
        rw [σD.apply_symm_apply]
        simp only [σB, σD, tensorGaloisAction_algebraMap, ψ.commutes] }
  have hEvalMap (y : L ⊗[k] B) :
      Algebra.TensorProduct.map (AlgHom.id L L) (scalarTensorFiber r D₀)
        (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B) y) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D₀)
        (Algebra.TensorProduct.map (AlgHom.id L L) (scalarTensorFiber r D₀) y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul l b => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hEvalG (x : T ⊗[A] B) : tensorFiberEvaluation r (σD (g x)) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D₀) (tensorFiberEvaluation r (ψ x)) := by
    change tensorFiberEvaluation r (σD (σD.symm (ψ (σB x)))) = _
    rw [σD.apply_symm_apply]
    simp only [ψ, σB, tensorScalarModelFromFiber_evaluation, tensorBaseChangeSwap_galois, hEvalMap]
  have hg : ψ.toAlgHom = g :=
    splitEtale_algHom_eq_of_same_fiber (tensorAugmentation r) (ψ.trans e) e ψ.toAlgHom g fun x =>
      (tensorFiberEvaluation_eq_iff r (ψ x) (g x)).mp (by
      let σ₀ := Algebra.TensorProduct.congr σ (AlgEquiv.refl : D₀ ≃ₐ[k] D₀)
      apply σ₀.injective
      change Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D₀) (tensorFiberEvaluation r (ψ x)) =
        Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D₀) (tensorFiberEvaluation r (g x))
      exact (hEvalG x).symm.trans (tensorFiberEvaluation_galois r σ (g x)))
  intro x
  have hx := congrArg σD (AlgHom.congr_fun hg x)
  change σD (ψ x) = σD (σD.symm (ψ (σB x))) at hx
  rwa [σD.apply_symm_apply] at hx

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxRecDepth 2500 in
/-- If a finite Galois coefficient extension splits an algebra over an augmented
base, its original model is the base change of its fiber at the augmentation. -/
theorem nonempty_scalarModelFromFiber_of_galois_split
    [FiniteDimensional k L] [IsGalois k L] [IsDomain T] (e : T ⊗[A] D ≃ₐ[T] (I → T)) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    Nonempty (B ≃ₐ[A] D) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra L (T ⊗[A] B) := tensorBaseChangeFieldAlgebra
  letI : Algebra L (T ⊗[A] D) := tensorBaseChangeFieldAlgebra
  let ψ : T ⊗[A] B ≃ₐ[T] T ⊗[A] D := tensorScalarModelFromFiber r e
  let ψL : T ⊗[A] B ≃ₐ[L] T ⊗[A] D :=
    AlgEquiv.ofRingEquiv (f := ψ.toRingEquiv) fun l => ψ.commutes (algebraMap L T l)
  let jB : T ⊗[A] B ≃ₐ[L] (L ⊗[k] B) := tensorBaseChangeSwap
  let jD : T ⊗[A] D ≃ₐ[L] (L ⊗[k] D) := tensorBaseChangeSwap
  let u := (jB.symm.trans ψL).trans jD
  have hu (σ : L ≃ₐ[k] L) (x : L ⊗[k] B) :
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D) (u x) =
        u (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B) x) := by
    obtain ⟨y, rfl⟩ := jB.surjective x
    have h (z : T ⊗[A] B) : u (jB z) = jD (ψ z) := by
      change jD (ψ (jB.symm (jB z))) = _
      rw [jB.symm_apply_apply]
    rw [h, ← tensorBaseChangeSwap_galois, ← tensorBaseChangeSwap_galois, h]
    exact congrArg jD (tensorScalarModelFromFiber_galois r e σ y)
  obtain ⟨f, hf⟩ := exists_algEquiv_of_galois_equivariant (k := k) (L := L) (D := D) u hu
  refine ⟨AlgEquiv.ofRingEquiv (f := f.toRingEquiv) fun a => ?_⟩
  apply (includeRight_injective (A := L) (algebraMap k L).injective)
  let t : T := (1 : L) ⊗ₜ[k] a
  have hB : jB (algebraMap T (T ⊗[A] B) t) = (1 : L) ⊗ₜ[k] algebraMap A B a := by
    change tensorBaseChangeSwap (((1 : L) ⊗ₜ[k] a) ⊗ₜ[A] (1 : B)) = _
    rw [tensorBaseChangeSwap_tmul, Algebra.smul_def, mul_one]
  have hD : jD (algebraMap T (T ⊗[A] D) t) = (1 : L) ⊗ₜ[k] algebraMap A D a := by
    change tensorBaseChangeSwap (((1 : L) ⊗ₜ[k] a) ⊗ₜ[A] (1 : D)) = _
    rw [tensorBaseChangeSwap_tmul, Algebra.smul_def, mul_one]
  change (1 : L) ⊗ₜ[k] f (algebraMap A B a) = (1 : L) ⊗ₜ[k] algebraMap A D a
  have h := AlgEquiv.congr_fun hf ((1 : L) ⊗ₜ[k] algebraMap A B a)
  change (1 : L) ⊗ₜ[k] f (algebraMap A B a) = u (1 ⊗ₜ[k] algebraMap A B a) at h
  rw [h, ← hB, ← hD]
  change jD (ψ (jB.symm (jB (algebraMap T (T ⊗[A] B) t)))) = _
  rw [jB.symm_apply_apply, ψ.commutes]

end

end EValuesFactorization
