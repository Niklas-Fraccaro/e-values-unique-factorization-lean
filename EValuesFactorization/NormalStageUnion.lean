import EValuesFactorization.EmbeddedFractionStages
import EValuesFactorization.NormalLocalizedBaseChange

/-! Normality of exhaustive unions, including unions after a normal base change. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

/-- Normality of an ascending exhaustive family of subrings passes to its union. -/
theorem isIntegrallyClosed_of_subring_exhaustion {R : Type*} [CommRing R] [IsDomain R]
    (A : ℕ → Subring R) (hA : Monotone A) (hcover : ∀ x : R, ∃ i, x ∈ A i)
    (hNormal : ∀ i, IsIntegrallyClosed (A i)) : IsIntegrallyClosed R := by
  classical
  let F := FractionRing R
  refine (isIntegrallyClosed_iff F).mpr ?_
  intro x hx
  obtain ⟨p, hp, halg⟩ := hx
  obtain ⟨i, hi⟩ := embeddedFractionStage_cover F A hA hcover x
  choose stage hs using hcover
  let j := max i (p.coeffs.sup stage)
  let AJ := A j
  let K := embeddedFractionStage F AJ
  let y : K := ⟨x, embeddedFractionStage_mono F (hA (le_max_left _ _)) hi⟩
  have hlifts : p ∈ Polynomial.lifts AJ.subtype := by
    apply (Polynomial.lifts_iff_coeffs_subset_range p).mpr
    exact fun a ha => ⟨⟨a, hA ((Finset.le_sup ha).trans (le_max_right _ _)) (hs a)⟩, rfl⟩
  obtain ⟨q, hq, _, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hp
  have hy : IsIntegral AJ y := by
    refine ⟨q, hqm, ?_⟩
    apply K.subtype.injective
    change K.subtype (q.eval₂ (algebraMap AJ K) y) = K.subtype 0
    have hcomp : K.subtype.comp (algebraMap AJ K) = (algebraMap R F).comp AJ.subtype :=
      RingHom.ext (embeddedFractionStage_algebraMap F AJ)
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq, map_zero]
    exact halg
  letI : IsIntegrallyClosed AJ := hNormal j
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hy
  exact ⟨a, (embeddedFractionStage_algebraMap F AJ a).symm.trans (congrArg Subtype.val ha)⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- For a union of flat stages, normality of all the domain tensor stages implies normality
of the tensor algebra of the union. The left domain may be torsion-free over the base without being flat. -/
theorem isIntegrallyClosed_tensor_of_subring_exhaustion
    {R S N : Type} [CommRing R] [IsDomain R] [CommRing S] [CommRing N] [IsDomain N]
    [Algebra R S] [Algebra R N] [IsDomain (N ⊗[R] S)]
    (A : ℕ → Subring S) [∀ i, Algebra R (A i)] [∀ i, IsScalarTower R (A i) S]
    (hA : Monotone A) (hcover : ∀ x : S, ∃ i, x ∈ A i)
    (hFlat : ∀ i, Module.Flat R (A i)) (hN : Function.Injective (algebraMap R N))
    (hNormal : ∀ i, ∀ [IsDomain (N ⊗[R] A i)], IsIntegrallyClosed (N ⊗[R] A i)) :
    IsIntegrallyClosed (N ⊗[R] S) := by
  let f (i : ℕ) : (N ⊗[R] A i) →ₐ[R] (N ⊗[R] S) :=
    Algebra.TensorProduct.map (AlgHom.id R N) (IsScalarTower.toAlgHom R (A i) S)
  have hf (i : ℕ) : Function.Injective (f i) := by
    letI := hFlat i
    exact tensor_map_right_injective_of_flat hN _ Subtype.val_injective
  let B (i : ℕ) := (f i).toRingHom.range
  have hB : Monotone B := by
    rintro i j hij _ ⟨x, rfl⟩
    let e : (A i) →ₐ[R] (A j) :=
      { Subring.inclusion (hA hij) with
        commutes' := fun r => Subtype.ext ((IsScalarTower.algebraMap_apply R (A i) S r).symm.trans
          (IsScalarTower.algebraMap_apply R (A j) S r)) }
    let g := Algebra.TensorProduct.map (AlgHom.id R N) e
    refine ⟨g x, ?_⟩
    have hcomp : (f j).comp g = f i := Algebra.TensorProduct.ext' fun _ _ => rfl
    exact AlgHom.congr_fun hcomp x
  have hcover' (x : N ⊗[R] S) : ∃ i, x ∈ B i := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (B 0).zero_mem⟩
    | tmul n s =>
      obtain ⟨i, hi⟩ := hcover s
      exact ⟨i, n ⊗ₜ[R] (⟨s, hi⟩ : A i), rfl⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨max i j, (B (max i j)).add_mem (hB (le_max_left _ _) hi) (hB (le_max_right _ _) hj)⟩
  refine isIntegrallyClosed_of_subring_exhaustion B hB hcover' fun i => ?_
  let g := (f i).toRingHom
  letI : IsDomain (N ⊗[R] A i) := Function.Injective.isDomain g (hf i)
  letI : IsIntegrallyClosed (N ⊗[R] A i) := hNormal i
  let e : (N ⊗[R] A i) ≃+* B i := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => hf i (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  exact isIntegrallyClosed_of_equiv e

end

end EValuesFactorization
