import EValuesFactorization.PrimeTransitionFactorial
import EValuesFactorization.TensorFactorialUnion

/-! Factoriality of the base-changed union using only finite tensor splittings. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

universe u v

variable {k K C : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [CommRing C] [IsDomain C] [Algebra k C] {I : Type v} [SemilatticeSup I]

local instance : IsDomain (K ⊗[k] C) := tensorProduct_isDomain_of_isAlgClosed

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- Splittings of the individual finite transitions suffice for factoriality
of the base-changed union. The splittings need only identify each stage
inclusion with the inclusion of the first factor. -/
theorem uniqueFactorizationMonoid_tensorUnion_of_transitionSplittings
    (S : I → Subalgebra k C) (hMono : Monotone S) (hCover : ∀ c : C, ∃ i, c ∈ S i)
    (D : I → I → Type u) [∀ i j, CommRing (D i j)] [∀ i j, Algebra k (D i j)]
    [∀ i j, IsDomain (D i j)]
    (split : ∀ i j, i ≤ j → (S i ⊗[k] D i j) ≃ₐ[k] S j)
    (hSplit : ∀ i j (h : i ≤ j) (x : S i),
      split i j h (x ⊗ₜ[k] (1 : D i j)) = Subalgebra.inclusion (hMono h) x)
    (factorial : ∀ i, UniqueFactorizationMonoid (K ⊗[k] S i)) :
    UniqueFactorizationMonoid (K ⊗[k] C) := by
  let A (i : I) := (tensorRightStageMap K (S i)).range.toSubring
  let e (i : I) : K ⊗[k] S i ≃ₐ[K] (tensorRightStageMap K (S i)).range :=
    AlgEquiv.ofInjective _ (tensorRightStageMap_injective_of_field (K := K) (S i))
  let f {i j : I} (h : i ≤ j) : K ⊗[k] S i →ₐ[k] K ⊗[k] S j :=
    Algebra.TensorProduct.map (AlgHom.id k K) (Subalgebra.inclusion (hMono h))
  have hMap {i j : I} (h : i ≤ j) (x : K ⊗[k] S i) :
      tensorRightStageMap K (S j) (f h x) = tensorRightStageMap K (S i) x := by
    suffices heq : ((tensorRightStageMap K (S j)).restrictScalars k).comp (f h) =
        (tensorRightStageMap K (S i)).restrictScalars k from DFunLike.congr_fun heq x
    exact Algebra.TensorProduct.ext' fun _ _ => rfl
  have hA : Monotone A := by
    rintro i j h x ⟨y, rfl⟩
    exact ⟨f h y, hMap h y⟩
  have hDirected : Directed (· ≤ ·) S :=
    fun i j => ⟨i ⊔ j, hMono le_sup_left, hMono le_sup_right⟩
  have hAll (x : K ⊗[k] C) : ∃ i, x ∈ A i := by
    obtain ⟨i, y, hy⟩ := tensorRightStageMap_cover S hDirected hCover x
    exact ⟨i, y, hy⟩
  refine uniqueFactorizationMonoid_of_primeStageTransitions A hA hAll
    (fun i => (e i).toMulEquiv.uniqueFactorizationMonoid (factorial i)) ?_
  intro i j h p hp
  obtain ⟨x, rfl⟩ := (e i).surjective p
  have hx : Prime x := (MulEquiv.prime_iff (e i).toMulEquiv).mp hp
  let g : (K ⊗[k] S i) ⊗[k] D i j ≃ₐ[k] K ⊗[k] S j :=
    (Algebra.TensorProduct.assoc k K (S i) (D i j)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) (split i j h))
  have hg (y : K ⊗[k] S i) : g (algebraMap _ ((K ⊗[k] S i) ⊗[k] D i j) y) = f h y := by
    let l : K ⊗[k] S i →ₐ[k] (K ⊗[k] S i) ⊗[k] D i j :=
      Algebra.TensorProduct.includeLeft
    suffices heq : g.toAlgHom.comp l = f h from DFunLike.congr_fun heq y
    apply Algebra.TensorProduct.ext'
    intro a b
    change (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) (split i j h))
      (Algebra.TensorProduct.assoc k K (S i) (D i j) ((a ⊗ₜ b) ⊗ₜ (1 : D i j))) =
        a ⊗ₜ[k] Subalgebra.inclusion (hMono h) b
    rw [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    change a ⊗ₜ[k] split i j h (b ⊗ₜ[k] (1 : D i j)) = _
    rw [hSplit]
  have hPrime := prime_tensorProduct_of_field_baseChange
    (fun L _ _ => tensorProduct_isDomain_of_isAlgClosed (k := k) (A := L) (C := D i j)) hx
  have hPrime' := prime_image_ringEquiv g.toRingEquiv hPrime
  change Prime (g (algebraMap _ ((K ⊗[k] S i) ⊗[k] D i j) x)) at hPrime'
  rw [hg] at hPrime'
  have hIncl : Subring.inclusion (hA h) (e i x) = e j (f h x) :=
    Subtype.ext (hMap h x).symm
  rw [hIncl]
  exact prime_image_ringEquiv (e j).toRingEquiv hPrime'

end EValuesFactorization
