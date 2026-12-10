import EValuesFactorization.FiniteTensorSupport

/-! A finite tensor chart splits into the old factors and the newly added factors. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

section FiniteFamilies

variable {k I : Type} [Field k] {F : I → Type} [∀ i, CommRing (F i)] [∀ i, Algebra k (F i)]

private def finsetTensorInclusion {s t : Finset I} (h : s ⊆ t) :
    (⨂[k] i : s, F i.val) →ₐ[k] (⨂[k] i : t, F i.val) := by
  classical
  exact finiteTensorLift fun i : s =>
    PiTensorProduct.singleAlgHom (R := k) (A := fun j : t => F j.val) ⟨i.val, h i.property⟩

open scoped Classical in
private theorem finsetTensorInclusion_single {s t : Finset I}
    (h : s ⊆ t) (i : s) (x : F i.val) :
    finsetTensorInclusion (F := F) h
      (PiTensorProduct.singleAlgHom (R := k) (A := fun j : s => F j.val) i x) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun j : t => F j.val) ⟨i.val, h i.property⟩ x := by
  classical
  exact finiteTensorLift_single
    (fun j : s => PiTensorProduct.singleAlgHom (R := k) (A := fun j : t => F j.val) ⟨j.val, h j.property⟩)
    i x

open scoped Classical in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem exists_finsetTensorSplit {s t : Finset I} (h : s ⊆ t) :
    ∃ e : (⨂[k] i : t, F i.val) ≃ₐ[k] ((⨂[k] i : s, F i.val) ⊗[k] (⨂[k] i : (t \ s : Finset I), F i.val)),
      e.toAlgHom.comp (finsetTensorInclusion (F := F) h) = Algebra.TensorProduct.includeLeft := by
  classical
  let A := ⨂[k] i : s, F i.val
  let B := ⨂[k] i : (t \ s : Finset I), F i.val
  let T := ⨂[k] i : t, F i.val
  let j₁ : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let j₂ : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let l : A →ₐ[k] T := finsetTensorInclusion (F := F) h
  let r : B →ₐ[k] T := finsetTensorInclusion (F := F) Finset.sdiff_subset
  let split (i : t) : F i.val →ₐ[k] A ⊗[k] B :=
    if hi : i.val ∈ s then
      j₁.comp (PiTensorProduct.singleAlgHom (R := k) (A := fun a : s => F a.val) ⟨i.val, hi⟩)
    else
      j₂.comp (PiTensorProduct.singleAlgHom (R := k) (A := fun a : (t \ s : Finset I) => F a.val)
        ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩)
  let f := finiteTensorLift (R := k) (A := fun i : t => F i.val) split
  have fSingle (i : t) (x : F i.val) : f (PiTensorProduct.singleAlgHom (R := k)
      (A := fun j : t => F j.val) i x) = split i x := finiteTensorLift_single split i x
  let g : A ⊗[k] B →ₐ[k] T := Algebra.TensorProduct.productMap l r
  have fL : f.comp l = j₁ := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change f (l (PiTensorProduct.singleAlgHom i x)) = _
    rw [show l _ = _ from finsetTensorInclusion_single h i x, fSingle]
    simp only [split, dif_pos i.property, AlgHom.comp_apply] <;> rfl
  have fR : f.comp r = j₂ := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change f (r (PiTensorProduct.singleAlgHom i x)) = _
    rw [show r _ = _ from finsetTensorInclusion_single Finset.sdiff_subset i x, fSingle]
    have hn := (Finset.mem_sdiff.mp i.property).2
    simp only [split, dif_neg hn, AlgHom.comp_apply] <;> rfl
  have gL : g.comp j₁ = l := by
    apply AlgHom.ext
    intro x
    change l x * r 1 = l x
    rw [map_one, mul_one]
  have gR : g.comp j₂ = r := by
    apply AlgHom.ext
    intro x
    change l 1 * r x = r x
    rw [map_one, one_mul]
  have fg : f.comp g = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext
    · change (f.comp g).comp j₁ = (AlgHom.id _ _).comp j₁
      rw [AlgHom.comp_assoc, gL, fL, AlgHom.id_comp]
    · change (f.comp g).comp j₂ = (AlgHom.id _ _).comp j₂
      rw [AlgHom.comp_assoc, gR, fR, AlgHom.id_comp]
  have gf : g.comp f = AlgHom.id k _ := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change g (f (PiTensorProduct.singleAlgHom i x)) = PiTensorProduct.singleAlgHom i x
    rw [fSingle]
    by_cases hi : i.val ∈ s
    · simp only [split, dif_pos hi, AlgHom.comp_apply]
      rw [show g (j₁ _) = l _ from AlgHom.congr_fun gL _]
      exact finsetTensorInclusion_single h ⟨i.val, hi⟩ x
    · simp only [split, dif_neg hi, AlgHom.comp_apply]
      rw [show g (j₂ _) = r _ from AlgHom.congr_fun gR _]
      exact finsetTensorInclusion_single Finset.sdiff_subset
        (⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩ : (t \ s : Finset I)) x
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, fL⟩

end FiniteFamilies

open scoped Classical in
/-- Splitting a finite group tensor identifies the inclusion of the old factors with
inclusion into the left tensor factor. -/
theorem exists_finiteSupportSplit {k I C : Type} [Field k] [CommRing C] [Algebra k C]
    (F : I → Subalgebra k C) {s t : Finset I} (h : s ⊆ t) :
    ∃ e : (⨂[k] i : t, F i.val) ≃ₐ[k] ((⨂[k] i : s, F i.val) ⊗[k] (⨂[k] i : (t \ s : Finset I), F i.val)),
      e.toAlgHom.comp (finiteSupportInclusion F h) = Algebra.TensorProduct.includeLeft :=
  exists_finsetTensorSplit (F := fun i => ↥(F i)) h

end

end EValuesFactorization
