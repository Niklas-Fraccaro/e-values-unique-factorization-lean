import EValuesFactorization.ActualValueStageGeometry
import EValuesFactorization.FiniteValueCoordinateSplit
import EValuesFactorization.SplitStageAbelianGalois

/-! Exhaustive finite coordinate stages after extending the coefficients. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar

variable {k K C J I : Type} [Field k] [Field K] [Algebra k K] [CommRing C] [Algebra k C]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

/-- Take the image of the specified finite supports after extending scalars. -/
def scalarCoordinateStageMap (F : I → Subalgebra k C) (s : Finset J) (t : Finset I) :
    (K ⊗[k] finiteValueCoordinateAlgebra F s t) →ₐ[K] K ⊗[k] (MvPolynomial J k ⊗[k] C) :=
  Algebra.TensorProduct.map (AlgHom.id K K) (finiteValueCoordinateMap F s t)

theorem scalarCoordinateStageMap_injective (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (s : Finset J) (t : Finset I) :
    Injective (scalarCoordinateStageMap (K := K) F s t) := by
  let j := scalarCoordinateStageMap (K := K) F s t
  let f := finiteValueCoordinateMap F s t
  letI : Module.Free k (finiteValueCoordinateAlgebra F s t) := Module.Free.of_divisionRing k _
  letI : Module.Free k K := Module.Free.of_divisionRing k K
  have h : (j.restrictScalars k).toLinearMap = TensorProduct.map (LinearMap.id : K →ₗ[k] K) f.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  change Injective (j.restrictScalars k).toLinearMap
  rw [h]
  exact TensorProduct.map_injective_of_flat_flat _ _ injective_id (finiteValueCoordinateMap_injective F hF s t)

/-- The coordinate inclusion on the finite tensors after extending scalars. -/
def scalarCoordinateTransition (F : I → Subalgebra k C)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    (K ⊗[k] finiteValueCoordinateAlgebra F s t) →ₐ[K] K ⊗[k] finiteValueCoordinateAlgebra F s' t' :=
  Algebra.TensorProduct.map (AlgHom.id K K)
    (Algebra.TensorProduct.map (MvPolynomial.rename (R := k) (fun j : s => (⟨j.val, hs j.property⟩ : s')))
      (finiteSupportInclusion F ht))

/-- The scalar coordinate transition commutes with the maps into the union. -/
theorem scalarCoordinateStageMap_comp (F : I → Subalgebra k C)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    (scalarCoordinateStageMap (K := K) F s' t').comp (scalarCoordinateTransition F hs ht) =
      scalarCoordinateStageMap F s t := by
  unfold scalarCoordinateStageMap scalarCoordinateTransition
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  exact congrArg (fun f : finiteValueCoordinateAlgebra F s t →ₐ[k] MvPolynomial J k ⊗[k] C =>
    Algebra.TensorProduct.map (AlgHom.id K K) f) (finiteValueCoordinateMap_comp F hs ht)

/-- The images in the scalar model preserve the specified inclusions. -/
theorem scalarCoordinateStage_range_mono (F : I → Subalgebra k C)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    (scalarCoordinateStageMap (K := K) F s t).range ≤ (scalarCoordinateStageMap (K := K) F s' t').range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, AlgHom.congr_fun (scalarCoordinateStageMap_comp F hs ht) x⟩

/-- Cofinal polynomial and group supports exhaust the scalar extension. -/
theorem scalarCoordinateStage_cover (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (s : ℕ → Finset J) (t : ℕ → Finset I) (hs : Monotone s) (ht : Monotone t)
    (hJ : ∀ u : Finset J, ∃ n, u ⊆ s n) (hI : ∀ u : Finset I, ∃ n, u ⊆ t n)
    (x : K ⊗[k] (MvPolynomial J k ⊗[k] C)) : ∃ n, x ∈ (scalarCoordinateStageMap F (s n) (t n)).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Subalgebra.zero_mem _⟩
  | tmul a x =>
      obtain ⟨n, y, rfl⟩ := finiteValueCoordinateMap_cover F hF s t hs ht hJ hI x
      exact ⟨n, a ⊗ₜ[k] y, rfl⟩
  | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨max n m, Subalgebra.add_mem _
        (scalarCoordinateStage_range_mono F (hs (le_max_left n m)) (ht (le_max_left n m)) hn)
        (scalarCoordinateStage_range_mono F (hs (le_max_right n m)) (ht (le_max_right n m)) hm)⟩

/-- A split coordinate transition remains split after extending scalars. -/
theorem scalarSplitTensor
    {A A' Q : Type} [CommRing A] [CommRing A'] [CommRing Q]
    [Algebra k A] [Algebra k A'] [Algebra k Q]
    (p : A →ₐ[k] A') (e : A' ≃ₐ[k] A ⊗[k] Q)
    (he : e.toAlgHom.comp p = Algebra.TensorProduct.includeLeft) :
    ∃ v : (K ⊗[k] A') ≃ₐ[k] (K ⊗[k] A) ⊗[k] Q,
      v.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k K) p) = Algebra.TensorProduct.includeLeft := by
  let v := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) e).trans
      (Algebra.TensorProduct.assoc k K A Q).symm
  refine ⟨v, Algebra.TensorProduct.ext' fun a b => ?_⟩
  have h : e (p b) = b ⊗ₜ[k] (1 : Q) := AlgHom.congr_fun he b
  change (Algebra.TensorProduct.assoc k K A Q).symm (a ⊗ₜ[k] e (p b)) = _
  rw [h, Algebra.TensorProduct.assoc_symm_tmul]
  rfl

private theorem scalarRange_faithfullyFlat_of_split
    {L M Q R : Type} [CommRing L] [CommRing M] [CommRing Q] [CommRing R]
    [Nontrivial L] [Nontrivial Q] [Algebra k L] [Algebra k M] [Algebra k Q]
    [Algebra K L] [Algebra K M] [Algebra K R] [IsScalarTower k K L] [IsScalarTower k K M]
    (j : L →ₐ[K] R) (j' : M →ₐ[K] R) (hj : Injective j) (hj' : Injective j')
    (c : L →ₐ[K] M) (hc : j'.comp c = j) (hle : j.range ≤ j'.range)
    (v : M ≃ₐ[k] L ⊗[k] Q)
    (hv : v.toAlgHom.comp (c.restrictScalars k) = Algebra.TensorProduct.includeLeft) :
    let X := j.range.toSubring
    let Y := j'.range.toSubring
    letI : Algebra X Y := (Subring.inclusion hle).toAlgebra
    Module.FaithfullyFlat X Y := by
  let X := j.range.toSubring
  let Y := j'.range.toSubring
  let U := L ⊗[k] Q
  let f : X →+* Y := Subring.inclusion hle
  let i : L →ₐ[k] U := Algebra.TensorProduct.includeLeft
  let eL := AlgEquiv.ofInjective j hj
  let eY := AlgEquiv.ofInjective j' hj'
  have hf (x : L) : f (eL x) = eY (c x) := Subtype.ext (AlgHom.congr_fun hc x).symm
  let eU : Y ≃+* U := eY.symm.toRingEquiv.trans v.toRingEquiv
  have hcomp (a : X) : eU (f a) = i (eL.symm a) := by
    obtain ⟨x, rfl⟩ := eL.surjective a
    change v (eY.symm (f (eL x))) = i (eL.symm (eL x))
    rw [hf, eY.symm_apply_apply, eL.symm_apply_apply]
    exact AlgHom.congr_fun hv x
  letI : Module.Free k Q := Module.Free.of_divisionRing k Q
  letI : Module.FaithfullyFlat k Q := inferInstance
  apply faithfullyFlat_of_ringModels eL.symm.toRingEquiv eU f i.toRingHom hcomp
  have hi : i.toRingHom.toAlgebra = (Algebra.TensorProduct.leftAlgebra : Algebra L U) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [hi]
  exact inferInstance

open scoped Classical in
/-- The literal inclusions between finite scalar coordinate stages are faithfully
flat because the added coordinates form the right tensor factor. -/
theorem scalarCoordinateStage_transition_faithfullyFlat
    [Nontrivial (K ⊗[k] (MvPolynomial J k ⊗[k] C))]
    (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    let X := (scalarCoordinateStageMap (K := K) F s t).range.toSubring
    let Y := (scalarCoordinateStageMap (K := K) F s' t').range.toSubring
    let hle : X ≤ Y := scalarCoordinateStage_range_mono F hs ht
    letI : Algebra X Y := (Subring.inclusion hle).toAlgebra
    Module.FaithfullyFlat X Y := by
  let A := finiteValueCoordinateAlgebra F s t
  let A' := finiteValueCoordinateAlgebra F s' t'
  let Q := finiteValueCoordinateAlgebra F (s' \ s) (t' \ t)
  let L := K ⊗[k] A
  let j := scalarCoordinateStageMap (K := K) F s t
  let j' := scalarCoordinateStageMap (K := K) F s' t'
  obtain ⟨e, he⟩ := exists_finiteValueCoordinateSplit F hs ht
  let p : A →ₐ[k] A' := Algebra.TensorProduct.map
    (MvPolynomial.rename (R := k) (fun j : s => (⟨j.val, hs j.property⟩ : s'))) (finiteSupportInclusion F ht)
  obtain ⟨v, hv⟩ := scalarSplitTensor (K := K) p e he
  let c := scalarCoordinateTransition (K := K) F hs ht
  letI : Nontrivial L := domain_nontrivial j.toRingHom j.map_zero j.map_one
  let jQ := scalarCoordinateStageMap (K := K) F (s' \ s) (t' \ t)
  let q := jQ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := Q)).toRingHom
  letI : Nontrivial Q := domain_nontrivial q q.map_zero q.map_one
  exact scalarRange_faithfullyFlat_of_split j j' (scalarCoordinateStageMap_injective F hF s t)
    (scalarCoordinateStageMap_injective F hF s' t') c (scalarCoordinateStageMap_comp F hs ht)
    (scalarCoordinateStage_range_mono F hs ht) v hv

end

end EValuesFactorization
