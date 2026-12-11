import EValuesFactorization.ValuationInertiaQuotients

/-! Identification of an inertia fixed field by all its finite Galois subfields. -/

namespace EValuesFactorization

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- In a finite quotient with surjective inertia restriction, the intermediate
field is fixed by closed normal inertia exactly when all its inertia groups
are trivial at the restricted valuations. -/
theorem le_fixedField_closedValuationInertia_iff_trivial_inertia
    (W : Set (ValuationSubring L)) (F : FiniteGaloisIntermediateField K L)
    (hSurj : ∀ w ∈ W, (valuationInertia (K := K) w).map
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (w.comap (algebraMap F L))) :
    F.toIntermediateField ≤ IntermediateField.fixedField (closedValuationInertia (K := K) W) ↔
      ∀ w ∈ W, valuationInertia (K := K) (w.comap (algebraMap F L)) = ⊥ := by
  rw [le_fixedField_closedValuationInertia_iff]
  apply forall_congr' fun w => imp_congr_right fun hw => ?_
  rw [← hSurj w hw, Subgroup.map_eq_bot_iff, IntermediateField.restrictNormalHom_ker]

private theorem adjoin_singleton_le_of_mem_normal
    (M : IntermediateField K L) [Normal K M] {x : L} (hx : x ∈ M) :
    (FiniteGaloisIntermediateField.adjoin K ({x} : Set L)).toIntermediateField ≤ M := by
  change IntermediateField.normalClosure K (IntermediateField.adjoin K {x}) L ≤ M
  exact IntermediateField.normalClosure_le_iff_of_normal.mpr
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx))

/-- A Galois subfield with exactly the finite Galois subextensions having
trivial inertia at the selected valuations is the fixed field of closed normal inertia. -/
theorem fixedField_closedValuationInertia_eq_of_finite_trivial_inertia
    (W : Set (ValuationSubring L)) (M : IntermediateField K L) [IsGalois K M]
    (hSurj : ∀ (F : FiniteGaloisIntermediateField K L) w, w ∈ W →
      (valuationInertia (K := K) w).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
        valuationInertia (K := K) (w.comap (algebraMap F L)))
    (hTest : ∀ F : FiniteGaloisIntermediateField K L,
      F.toIntermediateField ≤ M ↔
        ∀ w ∈ W, valuationInertia (K := K) (w.comap (algebraMap F L)) = ⊥) :
    IntermediateField.fixedField (closedValuationInertia (K := K) W) = M := by
  let H := closedValuationInertia (K := K) W
  let J := IntermediateField.fixedField H
  letI : H.Normal := closedValuationInertia_normal W
  have hIff (F : FiniteGaloisIntermediateField K L) : F.toIntermediateField ≤ J ↔ F.toIntermediateField ≤ M :=
    (le_fixedField_closedValuationInertia_iff_trivial_inertia W F (hSurj F)).trans (hTest F).symm
  apply le_antisymm
  · intro x hx
    let F := FiniteGaloisIntermediateField.adjoin K ({x} : Set L)
    have hF : x ∈ F.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K {x} (by simp)
    exact ((hIff F).mp (adjoin_singleton_le_of_mem_normal J hx)) hF
  · intro x hx
    let F := FiniteGaloisIntermediateField.adjoin K ({x} : Set L)
    have hF : x ∈ F.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K {x} (by simp)
    exact ((hIff F).mpr (adjoin_singleton_le_of_mem_normal M hx)) hF

end

end EValuesFactorization
