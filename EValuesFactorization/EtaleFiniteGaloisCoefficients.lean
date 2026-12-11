import EValuesFactorization.EtaleStageMorphisms
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! Finite Galois coefficient fields for maps of finite type algebras. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {k E C : Type} [Field k] [Field E] [Algebra k E] [CommRing C] [Algebra k C]

/-- Inclusion of the tensor algebra over a finite Galois coefficient field. -/
def finiteGaloisTensorInclusion (F : FiniteGaloisIntermediateField k E) :
    F ⊗[k] C →ₐ[k] E ⊗[k] C :=
  Algebra.TensorProduct.map F.toIntermediateField.val (AlgHom.id k C)

theorem finiteGaloisTensorInclusion_injective (F : FiniteGaloisIntermediateField k E) :
    Function.Injective (finiteGaloisTensorInclusion (C := C) F) :=
  TensorProduct.map_injective_of_flat_flat F.toIntermediateField.val.toLinearMap (LinearMap.id)
    F.toIntermediateField.val.injective Function.injective_id

private theorem finiteGaloisTensorRange_monotone :
    Monotone (fun F : FiniteGaloisIntermediateField k E => (finiteGaloisTensorInclusion (C := C) F).range) := by
  intro F G hFG
  let j : F ⊗[k] C →ₐ[k] G ⊗[k] C :=
    Algebra.TensorProduct.map (IntermediateField.inclusion hFG) (AlgHom.id k C)
  have hj : (finiteGaloisTensorInclusion G).comp j = finiteGaloisTensorInclusion F := by
    apply Algebra.TensorProduct.ext'
    intro x c
    rfl
  rintro _ ⟨x, rfl⟩
  exact ⟨j x, AlgHom.congr_fun hj x⟩

private theorem finiteGaloisTensorRange_cover [IsGalois k E] (x : E ⊗[k] C) :
    ∃ F : FiniteGaloisIntermediateField k E, x ∈ (finiteGaloisTensorInclusion F).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, (AlgHom.range _).zero_mem⟩
  | tmul l c =>
    let F := FiniteGaloisIntermediateField.adjoin k ({l} : Set E)
    have hl : l ∈ F.toIntermediateField :=
      FiniteGaloisIntermediateField.subset_adjoin k {l} (Set.mem_singleton l)
    exact ⟨F, ⟨(⟨l, hl⟩ : F) ⊗ₜ[k] c, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    exact ⟨F ⊔ G, (AlgHom.range _).add_mem
      (finiteGaloisTensorRange_monotone le_sup_left hF) (finiteGaloisTensorRange_monotone le_sup_right hG)⟩

/-- A map from a finite type algebra into a tensor over a Galois extension is
defined over one finite Galois intermediate field. -/
theorem exists_finiteGaloisTensor_factor_of_finiteType [IsGalois k E]
    {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (f : A →ₐ[k] E ⊗[k] C) :
    ∃ (F : FiniteGaloisIntermediateField k E) (g : A →ₐ[k] F ⊗[k] C),
      (finiteGaloisTensorInclusion F).comp g = f := by
  obtain ⟨F, g, hg⟩ := exists_factor_of_finiteType_of_monotone
    (fun F => (finiteGaloisTensorInclusion F).range) finiteGaloisTensorRange_monotone
    finiteGaloisTensorRange_cover f
  let i := finiteGaloisTensorInclusion (C := C) F
  let e := AlgEquiv.ofInjective i (finiteGaloisTensorInclusion_injective F)
  refine ⟨F, e.symm.toAlgHom.comp g, AlgHom.ext fun x => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (g x))).trans (AlgHom.congr_fun hg x)

private def finiteGaloisTensorLift
    {A : Type} [CommRing A] [Algebra k A] (F : FiniteGaloisIntermediateField k E)
    (g : A →ₐ[k] F ⊗[k] C) : F ⊗[k] A →ₐ[F] F ⊗[k] C :=
  Algebra.TensorProduct.lift (Algebra.ofId F (F ⊗[k] C)) g fun a b => by
    change (algebraMap F (F ⊗[k] C) a) * g b = g b * (algebraMap F (F ⊗[k] C) a)
    exact mul_comm (algebraMap F (F ⊗[k] C) a) (g b)

set_option maxHeartbeats 850000 in
private theorem compare_finiteGaloisTensor_map
    {A : Type} [CommRing A] [Algebra k A]
    (F : FiniteGaloisIntermediateField k E)
    (f : E ⊗[k] A →ₐ[E] E ⊗[k] C) (g : A →ₐ[k] F ⊗[k] C)
    (hg : ∀ x, finiteGaloisTensorInclusion F (g x) = f ((1 : E) ⊗ₜ[k] x)) :
    ∀ x, finiteGaloisTensorInclusion F (finiteGaloisTensorLift F g x) = f (finiteGaloisTensorInclusion F x) := by
  suffices h : (finiteGaloisTensorInclusion F).comp
        ((finiteGaloisTensorLift F g).restrictScalars k) =
      (f.restrictScalars k).comp (finiteGaloisTensorInclusion F) from AlgHom.congr_fun h
  apply Algebra.TensorProduct.ext'
  intro l a
  change finiteGaloisTensorInclusion F ((l ⊗ₜ[k] (1 : C)) * g a) = f ((l : E) ⊗ₜ[k] a)
  rw [map_mul, hg]
  change ((l : E) ⊗ₜ[k] (1 : C)) * f ((1 : E) ⊗ₜ[k] a) = f ((l : E) ⊗ₜ[k] a)
  have hl : f ((l : E) ⊗ₜ[k] (1 : A)) = (l : E) ⊗ₜ[k] (1 : C) := f.commutes (l : E)
  rw [← hl, ← map_mul]
  change f (((l : E) ⊗ₜ[k] (1 : A)) * ((1 : E) ⊗ₜ[k] a)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

set_option maxHeartbeats 850000 in
/-- An isomorphism after scalar extension to a Galois field is already
defined, together with its inverse, over one finite Galois intermediate field. -/
theorem exists_finiteGaloisTensor_algEquiv [IsGalois k E]
    {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Algebra.FiniteType k C]
    (e : E ⊗[k] A ≃ₐ[E] E ⊗[k] C) :
    ∃ (F : FiniteGaloisIntermediateField k E) (u : F ⊗[k] A ≃ₐ[F] F ⊗[k] C),
      ∀ x, finiteGaloisTensorInclusion F (u x) = e (finiteGaloisTensorInclusion F x) := by
  obtain ⟨F, f, hf⟩ := exists_finiteGaloisTensor_factor_of_finiteType
    ((e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight)
  obtain ⟨G, g, hg⟩ := exists_finiteGaloisTensor_factor_of_finiteType
    ((e.symm.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight)
  let H := F ⊔ G
  have hr {X : Type} [CommRing X] [Algebra k X]
      {F' : FiniteGaloisIntermediateField k E} (h : F' ≤ H) (x : F' ⊗[k] X) :
      finiteGaloisTensorInclusion F' x ∈ (finiteGaloisTensorInclusion H).range :=
    finiteGaloisTensorRange_monotone h ⟨x, rfl⟩
  let iC := AlgEquiv.ofInjective (finiteGaloisTensorInclusion (C := C) H)
    (finiteGaloisTensorInclusion_injective H)
  let iA := AlgEquiv.ofInjective (finiteGaloisTensorInclusion (C := A) H)
    (finiteGaloisTensorInclusion_injective H)
  let f' : A →ₐ[k] H ⊗[k] C := iC.symm.toAlgHom.comp
    (((finiteGaloisTensorInclusion F).comp f).codRestrict _ (fun x => hr le_sup_left (f x)))
  let g' : C →ₐ[k] H ⊗[k] A := iA.symm.toAlgHom.comp
    (((finiteGaloisTensorInclusion G).comp g).codRestrict _ (fun x => hr le_sup_right (g x)))
  let u := finiteGaloisTensorLift H f'
  let v := finiteGaloisTensorLift H g'
  have hu : ∀ x, finiteGaloisTensorInclusion H (u x) = e (finiteGaloisTensorInclusion H x) :=
    compare_finiteGaloisTensor_map H e.toAlgHom f' fun x =>
      (congrArg Subtype.val (iC.apply_symm_apply ⟨finiteGaloisTensorInclusion F (f x), hr le_sup_left (f x)⟩)).trans
        (AlgHom.congr_fun hf x)
  have hv : ∀ x, finiteGaloisTensorInclusion H (v x) = e.symm (finiteGaloisTensorInclusion H x) :=
    compare_finiteGaloisTensor_map H e.symm.toAlgHom g' fun x =>
      (congrArg Subtype.val (iA.apply_symm_apply ⟨finiteGaloisTensorInclusion G (g x), hr le_sup_right (g x)⟩)).trans
        (AlgHom.congr_fun hg x)
  refine ⟨H, AlgEquiv.ofAlgHom u v ?_ ?_, hu⟩
  · apply AlgHom.ext
    intro x
    apply finiteGaloisTensorInclusion_injective H
    change finiteGaloisTensorInclusion H (u (v x)) = finiteGaloisTensorInclusion H x
    rw [hu, hv, e.apply_symm_apply]
  · apply AlgHom.ext
    intro x
    apply finiteGaloisTensorInclusion_injective H
    change finiteGaloisTensorInclusion H (v (u x)) = finiteGaloisTensorInclusion H x
    rw [hv, hu, e.symm_apply_apply]

/-- Descending an equivalence also descends compatibility with the structural
maps of any common base algebra. -/
theorem exists_finiteGaloisTensor_algEquiv_over_base [IsGalois k E]
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra.FiniteType k C] (b : A →ₐ[k] B) (c : A →ₐ[k] C)
    (e : E ⊗[k] B ≃ₐ[E] E ⊗[k] C)
    (he : ∀ a, e ((1 : E) ⊗ₜ[k] b a) = (1 : E) ⊗ₜ[k] c a) :
    ∃ (F : FiniteGaloisIntermediateField k E) (u : F ⊗[k] B ≃ₐ[F] F ⊗[k] C),
      ∀ t, u (Algebra.TensorProduct.map (AlgHom.id F F) b t) =
        Algebra.TensorProduct.map (AlgHom.id F F) c t := by
  obtain ⟨F, u, hu⟩ := exists_finiteGaloisTensor_algEquiv e
  have h (a : A) : u ((1 : F) ⊗ₜ[k] b a) = (1 : F) ⊗ₜ[k] c a := by
    apply finiteGaloisTensorInclusion_injective F
    rw [hu]
    exact he a
  refine ⟨F, u, ?_⟩
  suffices hh : u.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id F F) b) =
      Algebra.TensorProduct.map (AlgHom.id F F) c from AlgHom.congr_fun hh
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext fun l => ((u.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id F F) b)).commutes l).trans
      ((Algebra.TensorProduct.map (AlgHom.id F F) c).commutes l).symm
  · exact AlgHom.ext h

end

end EValuesFactorization
