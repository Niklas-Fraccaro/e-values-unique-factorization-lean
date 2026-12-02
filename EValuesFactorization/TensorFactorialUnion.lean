import EValuesFactorization.TensorDecompositionUnion
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.Stages
import EValuesFactorization.TensorStages

/-! Factoriality of the base change of a directed union of tensor-split subalgebras. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

universe u v

variable {k K C : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing C] [Algebra k C]

theorem tensorRightStageMap_injective_of_field (S : Subalgebra k C) :
    Function.Injective (tensorRightStageMap K S) := by
  let f := (tensorRightStageMap K S).restrictScalars k
  have hf : f.toLinearMap = TensorProduct.map (LinearMap.id : K →ₗ[k] K) S.val.toLinearMap :=
    TensorProduct.ext' (fun _ _ => rfl)
  change Function.Injective f.toLinearMap
  rw [hf]
  exact TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id Subtype.val_injective

variable {D : Type u} [CommRing D] [Algebra k D]

/-- Base change of a compatible tensor splitting for a subalgebra. -/
def tensorUnionStageSplitting (S : Subalgebra k C) (e : (S ⊗[k] D) ≃ₐ[S] C) :
    (K ⊗[k] S) ⊗[k] D ≃ₐ[k] K ⊗[k] C :=
  (Algebra.TensorProduct.assoc k K S D).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) (e.restrictScalars k))

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
/-- The splitting identifies the tensor inclusion with the base-changed stage map. -/
theorem tensorUnionStageSplitting_apply_algebraMap (S : Subalgebra k C)
    (e : (S ⊗[k] D) ≃ₐ[S] C) (x : K ⊗[k] S) :
    tensorUnionStageSplitting S e (algebraMap _ ((K ⊗[k] S) ⊗[k] D) x) =
      tensorRightStageMap K S x := by
  let g := tensorUnionStageSplitting (K := K) S e
  let j : K ⊗[k] S →ₐ[k] (K ⊗[k] S) ⊗[k] D := Algebra.TensorProduct.includeLeft
  suffices h : g.toAlgHom.comp j = (tensorRightStageMap K S).restrictScalars k from
    DFunLike.congr_fun h x
  apply Algebra.TensorProduct.ext'
  intro b c
  have hc : e (c ⊗ₜ[k] 1) = (c : C) := e.commutes c
  change (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) (e.restrictScalars k))
    (Algebra.TensorProduct.assoc k K S D ((b ⊗ₜ c) ⊗ₜ (1 : D))) = b ⊗ₜ (c : C)
  rw [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change b ⊗ₜ[k] e (c ⊗ₜ[k] 1) = b ⊗ₜ[k] (c : C)
  rw [hc]

/-- A ring equivalence sends prime elements to prime elements. -/
theorem prime_image_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) {p : R} (hp : Prime p) : Prime (e p) :=
  (MulEquiv.prime_iff e).mpr hp

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
/-- A prime of a base-changed tensor-split subalgebra stays prime in the
base change of the ambient algebra. -/
theorem prime_tensorUnionStageMap [IsAlgClosed k] [IsDomain C]
    (S : Subalgebra k C) (e : (S ⊗[k] D) ≃ₐ[S] C)
    {p : K ⊗[k] S} (hp : Prime p) : Prime (tensorRightStageMap K S p) := by
  letI : IsDomain D := isDomain_of_tensorDecomposition_right e
  have h := prime_tensorProduct_of_field_baseChange
    (fun L _ _ => tensorProduct_isDomain_of_isAlgClosed (k := k) (A := L) (C := D)) hp
  let g := tensorUnionStageSplitting (K := K) S e
  have hg := prime_image_ringEquiv g.toRingEquiv h
  change Prime (tensorUnionStageSplitting S e (algebraMap _ ((K ⊗[k] S) ⊗[k] D) p)) at hg
  rwa [tensorUnionStageSplitting_apply_algebraMap] at hg

local instance tensorUnion_isDomain [IsAlgClosed k] [IsDomain C] : IsDomain (K ⊗[k] C) :=
  tensorProduct_isDomain_of_isAlgClosed

/-- If the base changes of the stages are factorial and each stage has a
compatible tensor complement, the base change of the union is factorial. -/
theorem uniqueFactorizationMonoid_tensorUnion_of_tensorSplittings
    [IsAlgClosed k] [IsDomain C] {I : Type v} (S : I → Subalgebra k C)
    (hd : Directed (· ≤ ·) S) (hcover : ∀ c : C, ∃ i, c ∈ S i)
    (D : I → Type u) [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
    (split : ∀ i, (S i ⊗[k] D i) ≃ₐ[S i] C)
    (factorial : ∀ i, UniqueFactorizationMonoid (K ⊗[k] S i)) :
    UniqueFactorizationMonoid (K ⊗[k] C) := by
  let A (i : I) : Subring (K ⊗[k] C) := (tensorRightStageMap K (S i)).range.toSubring
  let e (i : I) : K ⊗[k] S i ≃ₐ[K] (tensorRightStageMap K (S i)).range :=
    AlgEquiv.ofInjective _ (tensorRightStageMap_injective_of_field (K := K) (S i))
  have hA (x : K ⊗[k] C) : ∃ i, x ∈ A i := by
    obtain ⟨i, y, hy⟩ := tensorRightStageMap_cover S hd hcover x
    exact ⟨i, y, hy⟩
  refine uniqueFactorizationMonoid_of_primeStages A hA ?_ ?_
  · intro i
    exact (e i).toMulEquiv.uniqueFactorizationMonoid (factorial i)
  · intro i p hp
    obtain ⟨q, rfl⟩ := (e i).surjective p
    have hq := (MulEquiv.prime_iff (e i).toMulEquiv).mp hp
    exact prime_tensorUnionStageMap (S i) (split i) hq

end

end EValuesFactorization
