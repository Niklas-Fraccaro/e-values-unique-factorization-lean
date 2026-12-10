import EValuesFactorization.ExponentialLatticeGeometricFibers
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.LatticeSmooth
import EValuesFactorization.TensorStages
import Mathlib.RingTheory.TensorProduct.Free

/-! Divisor transition inputs for split geometric stages and lattice enlargements. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

universe u

private theorem principalFiberReduced_transport {A W Z : Type*}
    [CommRing A] [CommRing W] [CommRing Z] {f : A →+* W} {g : A →+* Z}
    (e : W ≃+* Z) (p : A) (he : e (f p) = g p)
    (h : principalFiberReduced f p) : principalFiberReduced g p := by
  let I := Ideal.span ({f p} : Set W)
  let J := Ideal.span ({g p} : Set Z)
  letI : IsReduced (W ⧸ I) := h
  have heq : J = I.map e.toRingHom := by
    change Ideal.span ({g p} : Set Z) = (Ideal.span ({f p} : Set W)).map e.toRingHom
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z : Z => Ideal.span ({z} : Set Z)) he.symm
  let t := Ideal.quotientEquiv I J e heq
  exact isReduced_of_injective t.symm t.symm.injective



section Models

variable (k R S C D : Type u) [Field k]
  [CommRing R] [CommRing S] [CommRing C] [CommRing D]
  [Algebra k R] [Algebra k S] [Algebra k C] [Algebra k D]

private def geomStageIncl : (R ⊗[k] C) →ₐ[k] R ⊗[k] (C ⊗[k] D) :=
  Algebra.TensorProduct.map (AlgHom.id k R) Algebra.TensorProduct.includeLeft

private def geomStageModel :
    letI : Algebra (R ⊗[k] C) (R ⊗[k] (C ⊗[k] D)) :=
      (geomStageIncl k R C D).toRingHom.toAlgebra
    ((R ⊗[k] C) ⊗[k] D) ≃ₐ[R ⊗[k] C] R ⊗[k] (C ⊗[k] D) := by
  let X := R ⊗[k] C
  let i := geomStageIncl k R C D
  letI : Algebra X (R ⊗[k] (C ⊗[k] D)) := i.toRingHom.toAlgebra
  let e := Algebra.TensorProduct.assoc k R C D
  have he : e.toAlgHom.comp (Algebra.TensorProduct.includeLeft (R := k) (A := X) (B := D)) = i :=
    Algebra.TensorProduct.ext' (fun _ _ => rfl)
  exact { toRingEquiv := e.toRingEquiv, commutes' := fun p => DFunLike.congr_fun he p }

variable [Algebra R S] [IsScalarTower k R S]

private def latticeStageIncl (T : Type u) [CommRing T] [Algebra k T] :
    (R ⊗[k] T) →ₐ[k] S ⊗[k] T :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) (AlgHom.id k T)

private def latticeStageModel (T : Type u) [CommRing T] [Algebra k T] :
    letI : Algebra (R ⊗[k] T) (S ⊗[k] T) := (latticeStageIncl k R S T).toRingHom.toAlgebra
    ((R ⊗[k] T) ⊗[R] S) ≃ₐ[R ⊗[k] T] S ⊗[k] T := by
  let X := R ⊗[k] T
  let Y := S ⊗[k] T
  let i := latticeStageIncl k R S T
  letI : Algebra X Y := i.toRingHom.toAlgebra
  let e : (X ⊗[R] S) ≃ₐ[R] Y :=
    (Algebra.TensorProduct.comm R X S).trans (Algebra.TensorProduct.cancelBaseChange k R R S T)
  let inc : X →ₐ[R] X ⊗[R] S := Algebra.TensorProduct.includeLeft
  have he : (e.toAlgHom.comp inc).restrictScalars k = i := by
    apply Algebra.TensorProduct.ext'
    intro x t
    change Algebra.TensorProduct.cancelBaseChange k R R S T
      ((1 : S) ⊗ₜ[R] (x ⊗ₜ[k] t)) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl
  exact { toRingEquiv := e.toRingEquiv, commutes' := fun p => DFunLike.congr_fun he p }

private def splitTensorTransition : (R ⊗[k] C) →ₐ[k] S ⊗[k] (C ⊗[k] D) :=
  (latticeStageIncl k R S (C ⊗[k] D)).comp (geomStageIncl k R C D)

private theorem splitTensorTransition_smooth [Algebra.Smooth R S] [Algebra.Smooth k D] :
    letI : Algebra (R ⊗[k] C) (S ⊗[k] (C ⊗[k] D)) :=
      (splitTensorTransition k R S C D).toRingHom.toAlgebra
    Algebra.Smooth (R ⊗[k] C) (S ⊗[k] (C ⊗[k] D)) := by
  let T := C ⊗[k] D
  let X := R ⊗[k] C
  let Y := R ⊗[k] T
  let Z := S ⊗[k] T
  letI : Algebra X Y := (geomStageIncl k R C D).toRingHom.toAlgebra
  letI : Algebra Y Z := (latticeStageIncl k R S T).toRingHom.toAlgebra
  letI : Algebra X Z := (splitTensorTransition k R S C D).toRingHom.toAlgebra
  letI : IsScalarTower X Y Z := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.Smooth X (X ⊗[k] D) := Algebra.Smooth.baseChange k D X
  letI : Algebra.Smooth Y (Y ⊗[R] S) := Algebra.Smooth.baseChange R S Y
  letI : Algebra.Smooth X Y := Algebra.Smooth.of_equiv (geomStageModel k R C D)
  let e : (Y ⊗[R] S) ≃ₐ[Y] Z := latticeStageModel k R S T
  letI : Algebra.Smooth Y Z := Algebra.Smooth.of_equiv (R := Y) (A := Y ⊗[R] S) (B := Z) e
  exact Algebra.Smooth.comp X Y Z

variable [IsAlgClosed k] [IsDomain R] [IsDomain S] [IsDomain C] [IsDomain D]

local instance splitTensorDomain {B E : Type u} [CommRing B] [CommRing E]
    [Algebra k B] [Algebra k E] [IsDomain B] [IsDomain E] : IsDomain (B ⊗[k] E) :=
  tensorProduct_isDomain_of_isAlgClosed

omit [IsAlgClosed k] in
private theorem splitTensorTransition_faithfullyFlat [Module.Free R S] :
    letI : Algebra (R ⊗[k] C) (S ⊗[k] (C ⊗[k] D)) :=
      (splitTensorTransition k R S C D).toRingHom.toAlgebra
    Module.FaithfullyFlat (R ⊗[k] C) (S ⊗[k] (C ⊗[k] D)) := by
  let T := C ⊗[k] D
  let X := R ⊗[k] C
  let Y := R ⊗[k] T
  let Z := S ⊗[k] T
  letI : Algebra X Y := (geomStageIncl k R C D).toRingHom.toAlgebra
  letI : Algebra Y Z := (latticeStageIncl k R S T).toRingHom.toAlgebra
  letI : Algebra X Z := (splitTensorTransition k R S C D).toRingHom.toAlgebra
  letI : IsScalarTower X Y Z := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Free X Y := Module.Free.of_equiv (geomStageModel k R C D).toLinearEquiv
  letI : Module.Free Y Z := Module.Free.of_equiv (latticeStageModel k R S T).toLinearEquiv
  exact Module.FaithfullyFlat.trans X Y Z

set_option maxHeartbeats 450000 in
omit [IsDomain R] [IsDomain S] [IsDomain C] in
private theorem splitTensorTransition_reduced
    (hRed : HasReducedPrincipalBaseChange.{u, u} R S)
    {p : R ⊗[k] C} (hp : Prime p) :
    principalFiberReduced (splitTensorTransition k R S C D).toRingHom p := by
  let T := C ⊗[k] D
  let X := R ⊗[k] C
  let Y := R ⊗[k] T
  let Z := S ⊗[k] T
  let i := geomStageIncl k R C D
  let f := latticeStageIncl k R S T
  letI : Algebra X Y := i.toRingHom.toAlgebra
  letI : Algebra Y Z := f.toRingHom.toAlgebra
  have hp' : Prime (algebraMap X (X ⊗[k] D) p) :=
    prime_tensorProduct_of_field_baseChange (fun K _ _ => tensorProduct_isDomain_of_isAlgClosed) hp
  have hq : Prime (i p) := by
    let e := geomStageModel k R C D
    exact (e.commutes p) ▸ (MulEquiv.prime_iff e.toRingEquiv).mpr hp'
  let E := latticeStageModel k R S T
  have he : E (algebraMap Y (Y ⊗[R] S) (i p)) = splitTensorTransition k R S C D p :=
    E.commutes (i p)
  have hr : principalFiberReduced f.toRingHom (i p) :=
    principalFiberReduced_transport E.toRingEquiv (i p) he (hRed Y hq)
  exact hr


set_option maxHeartbeats 400000 in
private theorem splitTensorTransition_divisorInputs [Module.Free R S]
    [UniqueFactorizationMonoid (R ⊗[k] C)] [UniqueFactorizationMonoid (S ⊗[k] (C ⊗[k] D))]
    (hRed : HasReducedPrincipalBaseChange.{u, u} R S) :
    let f := splitTensorTransition k R S C D
    (∀ p, Irreducible p → ¬ IsUnit (f p)) ∧
      (∀ p, Irreducible p → Squarefree (f p)) ∧
        ∀ {p q : R ⊗[k] C} {r : S ⊗[k] (C ⊗[k] D)},
          Irreducible p → Irreducible q → Irreducible r → r ∣ f p → r ∣ f q → Associated p q := by
  let T := C ⊗[k] D
  let X := R ⊗[k] C
  let Y := S ⊗[k] T
  let f := splitTensorTransition k R S C D
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain X := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain Y := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra X Y := f.toRingHom.toAlgebra
  letI : Module.FaithfullyFlat X Y := splitTensorTransition_faithfullyFlat k R S C D
  have hinj : Function.Injective (algebraMap X Y) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    have he := (⊥ : Ideal X).comap_map_eq_self_of_faithfullyFlat (B := Y)
    rw [Ideal.map_bot] at he
    exact he
  refine ⟨fun p hp => irreducible_map_not_isUnit_of_faithfullyFlat hp, ?_, ?_⟩
  · intro p hp
    exact squarefree_map_of_reduced_principalFiber hinj hp.ne_zero
      (splitTensorTransition_reduced k R S C D hRed
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp))
  · intro p q r hp hq hr hpa hpb
    exact associated_of_common_irreducible_factor_map hinj hp hq hr hpa hpb

end Models

section Exponential

local notation "k" => WideE.AlgebraicComplex
local notation "A[" H "]" => exponentialSubgroupAlgebra H

local instance splitDivisorStageAlgebra (H : AddSubgroup k) :
    Algebra k A[H] := (exponentialSubgroupAlgebra H).algebra

local instance splitDivisorStageModule (H : AddSubgroup k) :
    Module k A[H] := (exponentialSubgroupAlgebra H).algebra.toModule

set_option synthInstance.maxHeartbeats 120000 in
local instance splitExpTensorDomain {B E : Type u} [CommRing B] [CommRing E]
    [Algebra k B] [Algebra k E] [IsDomain B] [IsDomain E] : IsDomain (B ⊗[k] E) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  exact tensorProduct_isDomain_of_isAlgClosed

variable {H J : AddSubgroup k} (h : H ≤ J)
  (C D : Type) [CommRing C] [CommRing D] [Algebra k C] [Algebra k D]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 550000 in
/-- The simultaneous transition of the lattice factor and a split geometric factor. -/
def splitValueStageTransition :
    (A[H] ⊗[k] C) →ₐ[k] A[J] ⊗[k] (C ⊗[k] D) :=
  (Algebra.TensorProduct.map (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h))
    (Algebra.TensorProduct.includeLeft (R := k) (A := C) (B := D)))

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- The lattice and tensor enlargement in a split stage is faithfully flat. -/
theorem splitValueStageTransition_faithfullyFlat [IsDomain C] [IsDomain D] :
    let X := A[H] ⊗[k] C
    let Y := A[J] ⊗[k] (C ⊗[k] D)
    let f : X →+* Y := (splitValueStageTransition h C D).toRingHom
    letI : Algebra X Y := @RingHom.toAlgebra X Y inferInstance inferInstance f
    Module.FaithfullyFlat X Y := by
  dsimp only
  letI : Algebra A[H] A[J] := exponentialSubgroupExtension h
  letI : IsScalarTower k A[H] A[J] := IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  letI : Module.Free A[H] A[J] := exponentialSubgroupExtension_free h
  have hf : splitTensorTransition k A[H] A[J] C D = splitValueStageTransition h C D :=
    Algebra.TensorProduct.ext' (fun _ _ => rfl)
  simpa only [hf] using splitTensorTransition_faithfullyFlat k A[H] A[J] C D

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- A split transition between finitely generated lattices is smooth if the added factor is smooth. -/
theorem splitValueStageTransition_smooth (hH : H.FG) (hJ : J.FG) [Algebra.Smooth k D] :
    let X := A[H] ⊗[k] C
    let Y := A[J] ⊗[k] (C ⊗[k] D)
    let f : X →+* Y := (splitValueStageTransition h C D).toRingHom
    letI : Algebra X Y := @RingHom.toAlgebra X Y inferInstance inferInstance f
    Algebra.Smooth X Y := by
  dsimp only
  letI : Algebra A[H] A[J] := exponentialSubgroupExtension h
  letI : IsScalarTower k A[H] A[J] := IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  letI : Algebra.Smooth A[H] A[J] := exponentialSubgroupExtension_smooth h hH hJ
  have hf : splitTensorTransition k A[H] A[J] C D = splitValueStageTransition h C D :=
    Algebra.TensorProduct.ext' (fun _ _ => rfl)
  simpa only [hf] using splitTensorTransition_smooth k A[H] A[J] C D

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- In factorial split stages, prime images remain nonunits, are squarefree,
and have disjoint support for distinct prime classes. -/
theorem splitValueStageTransition_divisorInputs [IsDomain C] [IsDomain D] (hJ : J.FG)
    [IsDomain (A[H] ⊗[k] C)] [IsDomain (A[J] ⊗[k] (C ⊗[k] D))]
    [UniqueFactorizationMonoid (A[H] ⊗[k] C)]
    [UniqueFactorizationMonoid (A[J] ⊗[k] (C ⊗[k] D))] :
    let f := splitValueStageTransition h C D
    (∀ p, Irreducible p → ¬ IsUnit (f p)) ∧
      (∀ p, Irreducible p → Squarefree (f p)) ∧
        ∀ {p q : A[H] ⊗[k] C} {r : A[J] ⊗[k] (C ⊗[k] D)},
          Irreducible p → Irreducible q → Irreducible r → r ∣ f p → r ∣ f q → Associated p q := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let R : Type := A[H]
  let S : Type := A[J]
  letI : Algebra k R := (exponentialSubgroupAlgebra H).algebra
  letI : Algebra k S := (exponentialSubgroupAlgebra J).algebra
  letI : Algebra R S := exponentialSubgroupExtension h
  letI : IsScalarTower k R S := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    exact Subtype.ext rfl
  letI : Module.Free R S := exponentialSubgroupExtension_free h
  have hf : splitTensorTransition k R S C D = splitValueStageTransition h C D :=
    Algebra.TensorProduct.ext' (fun _ _ => rfl)
  have hRed : HasReducedPrincipalBaseChange.{0, 0} R S :=
    exponentialLattice_hasReducedPrincipalBaseChange (H := H) (J := J) h hJ
  simpa only [hf] using splitTensorTransition_divisorInputs k R S C D hRed

end Exponential
end EValuesFactorization
