import EValuesFactorization.SplitEtaleFiber

/-! Scalar extension and evaluation of augmented algebras. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

variable {k L A D : Type} [CommRing k] [CommRing L] [Algebra k L] [CommRing A] [Algebra k A]
  [CommRing D] [Algebra A D] [Algebra k D] [IsScalarTower k A D]

local instance (priority := 100) tensorRightAlgebra : Algebra A (L ⊗[k] A) :=
  Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

/-- Extending an augmentation to a larger coefficient field. -/
def tensorAugmentation (r : A →ₐ[k] k) : L ⊗[k] A →ₐ[L] L :=
  (Algebra.TensorProduct.rid k L L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) r)

theorem tensorAugmentation_tmul (r : A →ₐ[k] k) (l : L) (a : A) :
    tensorAugmentation (L := L) r (l ⊗ₜ[k] a) = algebraMap k L (r a) * l := by
  rw [tensorAugmentation, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_algHom, rid_tmul, Algebra.smul_def]

private def tensorBaseChangeSwapOverBase :
    (L ⊗[k] A) ⊗[A] D ≃+* (L ⊗[k] D) := by
  let e : (L ⊗[k] A) ≃ₐ[A] (A ⊗[k] L) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm k L A).toRingEquiv) fun a => by
      change Algebra.TensorProduct.comm k L A ((1 : L) ⊗ₜ[k] a) = a ⊗ₜ[k] (1 : L)
      rw [comm_tmul]
  letI : Algebra A (L ⊗[k] D) := ((includeRight : D →ₐ[k] L ⊗[k] D).toRingHom.comp
    (algebraMap A D)).toAlgebra
  let e' : D ⊗[k] L ≃ₐ[A] (L ⊗[k] D) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm k D L).toRingEquiv) fun a => by
      change Algebra.TensorProduct.comm k D L (algebraMap A D a ⊗ₜ[k] (1 : L)) =
        (1 : L) ⊗ₜ[k] algebraMap A D a
      rw [comm_tmul]
  exact ((((Algebra.TensorProduct.congr e (AlgEquiv.refl : D ≃ₐ[A] D)).trans
    (Algebra.TensorProduct.comm A (A ⊗[k] L) D)).trans (cancelBaseChange k A A D L)).trans e').toRingEquiv

/-- The coefficient field acts through the left factors of the two tensors. -/
def tensorBaseChangeFieldAlgebra : Algebra L ((L ⊗[k] A) ⊗[A] D) :=
  ((algebraMap (L ⊗[k] A) ((L ⊗[k] A) ⊗[A] D)).comp (algebraMap L (L ⊗[k] A))).toAlgebra

/-- The two equivalent ways of extending `D` by the coefficient field `L`. -/
def tensorBaseChangeSwap :
    letI : Algebra L ((L ⊗[k] A) ⊗[A] D) := tensorBaseChangeFieldAlgebra
    (L ⊗[k] A) ⊗[A] D ≃ₐ[L] (L ⊗[k] D) := by
  letI : Algebra L ((L ⊗[k] A) ⊗[A] D) := tensorBaseChangeFieldAlgebra
  refine AlgEquiv.ofRingEquiv (f := tensorBaseChangeSwapOverBase) fun l => ?_
  change tensorBaseChangeSwapOverBase ((l ⊗ₜ[k] (1 : A)) ⊗ₜ[A] (1 : D)) = l ⊗ₜ[k] (1 : D)
  simp [tensorBaseChangeSwapOverBase, Algebra.TensorProduct.congr, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.cancelBaseChange_tmul]

theorem tensorBaseChangeSwap_tmul (l : L) (a : A) (d : D) :
    tensorBaseChangeSwap ((l ⊗ₜ[k] a) ⊗ₜ[A] d) = l ⊗ₜ[k] (a • d) := by
  simp [tensorBaseChangeSwap, tensorBaseChangeSwapOverBase, Algebra.TensorProduct.congr,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul]

theorem tensorBaseChangeSwap_algebraMap (t : L ⊗[k] A) :
    tensorBaseChangeSwap (D := D) (algebraMap (L ⊗[k] A) ((L ⊗[k] A) ⊗[A] D) t) =
      Algebra.TensorProduct.map (AlgHom.id L L) (IsScalarTower.toAlgHom k A D) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l a =>
    change tensorBaseChangeSwap ((l ⊗ₜ[k] a) ⊗ₜ[A] (1 : D)) = _
    rw [tensorBaseChangeSwap_tmul, Algebra.smul_def, mul_one, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, IsScalarTower.toAlgHom_apply]

/-- Evaluation at the augmented point commutes with extension of the coefficient field. -/
def tensorBaseChangeFiberEquiv (r : A →ₐ[k] k) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
    L ⊗[L ⊗[k] A] ((L ⊗[k] A) ⊗[A] D) ≃ₐ[L] L ⊗[k] (k ⊗[A] D) := by
  let T := L ⊗[k] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra A L := ((algebraMap k L).comp r.toRingHom).toAlgebra
  letI : Algebra T L := (tensorAugmentation r).toRingHom.toAlgebra
  letI : IsScalarTower A k L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k L (r a) = tensorAugmentation r (1 ⊗ₜ[k] a)
    rw [tensorAugmentation_tmul, mul_one]
  letI : IsScalarTower L T L := IsScalarTower.of_algebraMap_eq fun l => by
    change l = tensorAugmentation r (l ⊗ₜ[k] (1 : A))
    rw [tensorAugmentation_tmul, map_one, map_one, one_mul]
  exact (cancelBaseChange A T L L D).trans (cancelBaseChange A k L L D).symm

theorem tensorBaseChangeFiberEquiv_one (r : A →ₐ[k] k) (l : L) (a : A) (d : D) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
    tensorBaseChangeFiberEquiv r ((1 : L) ⊗ₜ[L ⊗[k] A] ((l ⊗ₜ[k] a) ⊗ₜ[A] d)) =
      l ⊗ₜ[k] (r a ⊗ₜ[A] d) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
  simp only [tensorBaseChangeFiberEquiv, AlgEquiv.trans_apply, cancelBaseChange_tmul,
    cancelBaseChange_symm_tmul, Algebra.smul_def, mul_one]
  change (tensorAugmentation r (l ⊗ₜ[k] a)) ⊗ₜ[k] ((1 : k) ⊗ₜ[A] d) = _
  rw [tensorAugmentation_tmul, ← Algebra.smul_def, TensorProduct.smul_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable (C : Type) [CommRing C] [Algebra k C]

/-- Extending an algebra induced from the coefficient field can be computed
by first extending the coefficient algebra. -/
def tensorBaseChangeScalarEquiv :
    (L ⊗[k] A) ⊗[A] (A ⊗[k] C) ≃ₐ[L ⊗[k] A] (L ⊗[k] A) ⊗[L] (L ⊗[k] C) := by
  let T := L ⊗[k] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower k A T := Algebra.TensorProduct.right_isScalarTower
  exact (cancelBaseChange k A T T C).trans (cancelBaseChange k L T T C).symm

theorem tensorBaseChangeScalarEquiv_tmul (l : L) (a a' : A) (c : C) :
    tensorBaseChangeScalarEquiv C ((l ⊗ₜ[k] a) ⊗ₜ[A] (a' ⊗ₜ[k] c)) =
      (l ⊗ₜ[k] (a * a')) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] c) := by
  simp only [tensorBaseChangeScalarEquiv, AlgEquiv.trans_apply, cancelBaseChange_tmul,
    cancelBaseChange_symm_tmul, Algebra.smul_def]
  change (((1 : L) ⊗ₜ[k] a') * (l ⊗ₜ[k] a)) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] c) = _
  rw [tmul_mul_tmul, one_mul, mul_comm a' a]

variable {C}

/-- The Galois action fixes the coordinate algebra and acts on the coefficient field. -/
def tensorGaloisBase (σ : L ≃ₐ[k] L) : (L ⊗[k] A) ≃ₐ[A] (L ⊗[k] A) :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv)
    fun a => by
      change (σ (1 : L) ⊗ₜ[k] a) = 1 ⊗ₜ[k] a
      rw [map_one]

theorem tensorGaloisBase_tmul (σ : L ≃ₐ[k] L) (l : L) (a : A) :
    tensorGaloisBase σ (l ⊗ₜ[k] a) = σ l ⊗ₜ[k] a :=
  rfl

/-- Semilinear Galois action on the base-extended algebra. -/
def tensorGaloisAction (σ : L ≃ₐ[k] L) :
    (L ⊗[k] A) ⊗[A] D ≃ₐ[A] (L ⊗[k] A) ⊗[A] D :=
  Algebra.TensorProduct.congr (tensorGaloisBase σ) (AlgEquiv.refl : D ≃ₐ[A] D)

omit [Algebra k D] [IsScalarTower k A D] in
theorem tensorGaloisAction_tmul (σ : L ≃ₐ[k] L) (t : L ⊗[k] A) (d : D) :
    tensorGaloisAction σ (t ⊗ₜ[A] d) = tensorGaloisBase σ t ⊗ₜ[A] d :=
  rfl

omit [Algebra k D] [IsScalarTower k A D] in
theorem tensorGaloisAction_algebraMap (σ : L ≃ₐ[k] L) (t : L ⊗[k] A) :
    tensorGaloisAction σ (algebraMap (L ⊗[k] A) ((L ⊗[k] A) ⊗[A] D) t) =
      algebraMap (L ⊗[k] A) ((L ⊗[k] A) ⊗[A] D) (tensorGaloisBase σ t) :=
  tensorGaloisAction_tmul σ t (1 : D)

theorem tensorBaseChangeSwap_galois (σ : L ≃ₐ[k] L) (x : (L ⊗[k] A) ⊗[A] D) :
    tensorBaseChangeSwap (tensorGaloisAction σ x) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D) (tensorBaseChangeSwap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t d =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul l a =>
      rw [tensorGaloisAction_tmul, tensorGaloisBase_tmul, tensorBaseChangeSwap_tmul,
        tensorBaseChangeSwap_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl

/-- Evaluation at the extended augmentation with the fiber identified over the new field. -/
def tensorFiberEvaluation (r : A →ₐ[k] k) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    (L ⊗[k] A) ⊗[A] D →+* (L ⊗[k] (k ⊗[A] D)) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
  exact (tensorBaseChangeFiberEquiv r).toRingHom.comp
    (includeRight : ((L ⊗[k] A) ⊗[A] D) →ₐ[L ⊗[k] A]
      L ⊗[L ⊗[k] A] ((L ⊗[k] A) ⊗[A] D)).toRingHom

omit [Algebra k D] [IsScalarTower k A D] in
theorem tensorFiberEvaluation_eq_iff (r : A →ₐ[k] k) (x y : (L ⊗[k] A) ⊗[A] D) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
    tensorFiberEvaluation r x = tensorFiberEvaluation r y ↔
      (1 : L) ⊗ₜ[L ⊗[k] A] x = (1 : L) ⊗ₜ[L ⊗[k] A] y := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
  exact (tensorBaseChangeFiberEquiv r).injective.eq_iff

set_option synthInstance.maxHeartbeats 150000 in
theorem tensorFiberEvaluation_galois (r : A →ₐ[k] k) (σ : L ≃ₐ[k] L) (x : (L ⊗[k] A) ⊗[A] D) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    tensorFiberEvaluation r (tensorGaloisAction σ x) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k (k ⊗[A] D)) (tensorFiberEvaluation r x) := by
  letI : Algebra A k := r.toRingHom.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t d =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul l a =>
      letI : Algebra (L ⊗[k] A) L := (tensorAugmentation r).toRingHom.toAlgebra
      rw [tensorGaloisAction_tmul, tensorGaloisBase_tmul]
      change tensorBaseChangeFiberEquiv r ((1 : L) ⊗ₜ[L ⊗[k] A] ((σ l ⊗ₜ[k] a) ⊗ₜ[A] d)) =
        Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k (k ⊗[A] D))
          (tensorBaseChangeFiberEquiv r ((1 : L) ⊗ₜ[L ⊗[k] A] ((l ⊗ₜ[k] a) ⊗ₜ[A] d)))
      rw [tensorBaseChangeFiberEquiv_one, tensorBaseChangeFiberEquiv_one,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl

end

end EValuesFactorization
