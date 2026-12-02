import EValuesFactorization.TensorLocalization
import EValuesFactorization.TensorStageTransitionFactorial

/-! Factorial finite tensor stages suffice for the actual scalar localization. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

universe u v

variable {k B C E : Type u} [Field k] [IsAlgClosed k]
  [CommRing B] [IsDomain B] [CommRing C] [IsDomain C] [CommRing E] [Algebra B E]
  [Algebra k B] [Algebra k C] {I : Type v} [SemilatticeSup I]

local instance localizedStageDomain (S : Subalgebra k C) : IsDomain (FractionRing B ⊗[k] S) :=
  tensorProduct_isDomain_of_isAlgClosed

omit [IsAlgClosed k] [IsDomain C] in
set_option maxHeartbeats 1000000 in
/-- The finite tensor stages embed into the literal scalar localization and
exhaust it. -/
theorem exists_scalarLocalizationTensorStages
    (e : B ⊗[k] C ≃ₐ[B] E) (S : I → Subalgebra k C)
    (hMono : Monotone S) (hCover : ∀ c : C, ∃ i, c ∈ S i) :
    let L := Localization (scalarDenominators (algebraMap B E))
    ∃ T : I → Subring L, Monotone T ∧ (∀ x : L, ∃ i, x ∈ T i) ∧
      ∀ i, ∃ f : FractionRing B ⊗[k] S i ≃+* T i, ∀ x : FractionRing B ⊗[k] S i,
        scalarLocalizationTensorEquiv e (f x : L) = tensorRightStageMap (FractionRing B) (S i) x := by
  let eL := scalarLocalizationTensorEquiv e
  let L := Localization (scalarDenominators (algebraMap B E))
  let g (i : I) := eL.symm.toRingHom.comp (tensorRightStageMap (FractionRing B) (S i)).toRingHom
  let T (i : I) : Subring L := (g i).range
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j h x
    rintro ⟨y, rfl⟩
    let f := tensorRightStageInclusion (FractionRing B) (hMono h)
    exact ⟨f y, congrArg eL.symm (DFunLike.congr_fun
      (tensorRightStageMap_comp (B := FractionRing B) (hMono h)) y)⟩
  · intro x
    have hDir : Directed (· ≤ ·) S := fun i j => ⟨i ⊔ j, hMono le_sup_left, hMono le_sup_right⟩
    obtain ⟨i, y, hy⟩ := tensorRightStageMap_cover S hDir hCover (eL x)
    exact ⟨i, y, (congrArg eL.symm hy).trans (eL.symm_apply_apply x)⟩
  · intro i
    have hg : Function.Injective (g i) :=
      eL.symm.injective.comp (tensorRightStageMap_injective_of_field (S i))
    have hg' : Function.Injective (g i).rangeRestrict := by
      intro x y h
      apply hg
      exact congrArg (fun z : (g i).range => (z : L)) h
    let f := RingEquiv.ofBijective (g i).rangeRestrict ⟨hg', (g i).rangeRestrict_surjective⟩
    exact ⟨f, fun x => eL.apply_symm_apply (tensorRightStageMap (FractionRing B) (S i) x)⟩

/-- The finite tensor transition criterion gives factoriality of the localization
at the nonzero elements of the original coefficient ring. -/
theorem scalarLocalization_factorial_of_transitionSplittings
    [IsDomain (Localization (scalarDenominators (algebraMap B E)))]
    (e : B ⊗[k] C ≃ₐ[B] E) (S : I → Subalgebra k C)
    (hMono : Monotone S) (hCover : ∀ c : C, ∃ i, c ∈ S i)
    (D : I → I → Type u) [∀ i j, CommRing (D i j)] [∀ i j, Algebra k (D i j)]
    [∀ i j, IsDomain (D i j)]
    (split : ∀ i j, i ≤ j → (S i ⊗[k] D i j) ≃ₐ[k] S j)
    (hSplit : ∀ i j (h : i ≤ j) (x : S i),
      split i j h (x ⊗ₜ[k] (1 : D i j)) = Subalgebra.inclusion (hMono h) x)
    (factorial : ∀ i, UniqueFactorizationMonoid (FractionRing B ⊗[k] S i)) :
    UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B E))) := by
  let eL := scalarLocalizationTensorEquiv e
  letI : IsDomain (FractionRing B ⊗[k] C) := tensorProduct_isDomain_of_isAlgClosed
  exact eL.symm.toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_tensorUnion_of_transitionSplittings
      S hMono hCover D split hSplit factorial)

end

end EValuesFactorization
