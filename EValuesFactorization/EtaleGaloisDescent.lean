import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Fixed tensors and affine morphism descent for a finite Galois extension. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

set_option maxHeartbeats 850000 in
/-- The invariants of scalar extension by a finite Galois field are the original algebra. -/
theorem mem_tensor_includeRight_of_forall_galois_fixed
    {k L A : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [CommRing A] [Algebra k A] {x : L ⊗[k] A}
    (hx : ∀ σ : L ≃ₐ[k] L, Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) x = x) :
    x ∈ Set.range (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A) := by
  classical
  let b := Module.Free.chooseBasis k A
  let v := TensorProduct.equivFinsuppOfBasisRight (M := L) b
  have hCoeff (σ : L ≃ₐ[k] L) (y : L ⊗[k] A) (i : Module.Free.ChooseBasisIndex k A) :
      v (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) y) i = σ (v y i) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul l a =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change (TensorProduct.equivFinsuppOfBasisRight b) (σ l ⊗ₜ[k] a) i =
        σ ((TensorProduct.equivFinsuppOfBasisRight b) (l ⊗ₜ[k] a) i)
      simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  have hFixed := ((IsGalois.tfae (F := k) (E := L)).out 0 1).mp (inferInstance : IsGalois k L)
  have hRange (i : Module.Free.ChooseBasisIndex k A) :
      ∃ a : k, algebraMap k L a = v x i := by
    have hi : v x i ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) := by
      rintro ⟨σ, _⟩
      exact (hCoeff σ x i).symm.trans (congrArg (fun z => v z i) (hx σ))
    rw [hFixed] at hi
    exact IntermediateField.mem_bot.mp hi
  choose a ha using hRange
  let c := Finsupp.onFinset (v x).support a (fun i hi => Finsupp.mem_support_iff.mpr fun hz =>
    hi ((algebraMap k L).injective ((ha i).trans (hz.trans (map_zero (algebraMap k L)).symm))))
  refine ⟨b.repr.symm c, v.injective ?_⟩
  ext i
  change (TensorProduct.equivFinsuppOfBasisRight b) ((1 : L) ⊗ₜ[k] b.repr.symm c) i = v x i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, LinearEquiv.apply_symm_apply,
    Algebra.smul_def, mul_one, Finsupp.onFinset_apply, ha]

set_option maxHeartbeats 800000 in
/-- A scalar-extended morphism descends uniquely when the images of the original
elements are fixed under the Galois action on the coefficient field. -/
theorem existsUnique_algHom_of_forall_galois_fixed
    {k L A C : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    (f : (L ⊗[k] A) →ₐ[L] (L ⊗[k] C))
    (hf : ∀ (σ : L ≃ₐ[k] L) (a : A),
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k C) (f (1 ⊗ₜ[k] a)) = f (1 ⊗ₜ[k] a)) :
    ∃! g : A →ₐ[k] C, Algebra.TensorProduct.map (AlgHom.id L L) g = f := by
  let j : C →ₐ[k] L ⊗[k] C := Algebra.TensorProduct.includeRight
  let t : A →ₐ[k] L ⊗[k] C := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective
  have ht (a : A) : t a ∈ j.range :=
    mem_tensor_includeRight_of_forall_galois_fixed (fun σ => hf σ a)
  let e := AlgEquiv.ofInjective j hj
  let g : A →ₐ[k] C := e.symm.toAlgHom.comp (t.codRestrict j.range ht)
  have hg (a : A) : j (g a) = t a := congrArg Subtype.val (e.apply_symm_apply ⟨t a, ht a⟩)
  refine ⟨g, ?_, ?_⟩
  · apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun l => ((Algebra.TensorProduct.map (AlgHom.id L L) g).commutes l).trans (f.commutes l).symm
    · exact AlgHom.ext hg
  · intro g' hg'
    apply AlgHom.ext
    intro a
    apply hj
    have he := AlgHom.congr_fun hg' ((1 : L) ⊗ₜ[k] a)
    rw [hg a]
    simpa only [j, t, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply] using he

set_option maxHeartbeats 950000 in
/-- An equivalence over a finite Galois extension that commutes with the Galois
action on both scalar extensions descends with its inverse. -/
theorem exists_algEquiv_of_galois_equivariant
    {k L B D : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]
    (e : (L ⊗[k] B) ≃ₐ[L] (L ⊗[k] D))
    (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] B),
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D) (e x) =
        e (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B) x)) :
    ∃ f : B ≃ₐ[k] D, Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) f = e := by
  have hInv (σ : L ≃ₐ[k] L) (x : L ⊗[k] D) :
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B) (e.symm x) =
        e.symm (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D) x) := by
    apply e.injective
    simpa only [e.apply_symm_apply] using (he σ (e.symm x)).symm
  obtain ⟨f, hf, _⟩ := existsUnique_algHom_of_forall_galois_fixed e.toAlgHom
    (fun σ x => by
      simp only [AlgEquiv.coe_algHom, he, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply])
  obtain ⟨g, hg, _⟩ := existsUnique_algHom_of_forall_galois_fixed e.symm.toAlgHom
    (fun σ x => by
      simp only [AlgEquiv.coe_algHom, hInv, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply])
  have hF (x : B) : (1 : L) ⊗ₜ[k] f x = e (1 ⊗ₜ[k] x) := by
    simpa using AlgHom.congr_fun hf ((1 : L) ⊗ₜ[k] x)
  have hG (x : D) : (1 : L) ⊗ₜ[k] g x = e.symm (1 ⊗ₜ[k] x) := by
    simpa using AlgHom.congr_fun hg ((1 : L) ⊗ₜ[k] x)
  have hInjective (C : Type) [CommRing C] [Algebra k C] :
      Function.Injective (Algebra.TensorProduct.includeRight : C →ₐ[k] L ⊗[k] C) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective
  let e₀ := AlgEquiv.ofAlgHom f g
    (AlgHom.ext fun x => hInjective D (by
      change (1 : L) ⊗ₜ[k] f (g x) = 1 ⊗ₜ[k] x
      rw [hF, hG, e.apply_symm_apply]))
    (AlgHom.ext fun x => hInjective B (by
      change (1 : L) ⊗ₜ[k] g (f x) = 1 ⊗ₜ[k] x
      rw [hG, hF, e.symm_apply_apply]))
  refine ⟨e₀, ?_⟩
  exact AlgEquiv.ext fun x => AlgHom.congr_fun hf x

end

end EValuesFactorization
