import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! A function on an affine algebra after Galois scalar extension descends when its coefficients are fixed. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k K L A : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
  [CommRing A] [Algebra k A]

/-- In a tensor product with a Galois coefficient field, an element fixed
by every scalar automorphism is defined over the smaller coefficient field. -/
theorem exists_tensorCoefficient_of_galoisFixed (x : L ⊗[k] A)
    (h : ∀ σ : L ≃ₐ[K] L,
      Algebra.TensorProduct.map ((σ.restrictScalars k).toAlgHom) (AlgHom.id k A) x = x) :
    ∃ y : K ⊗[k] A,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k A) y = x := by
  classical
  let b := Module.Free.chooseBasis k A
  let e := b.baseChange L
  have hCoeff (σ : L ≃ₐ[K] L) (z : L ⊗[k] A) (i : Module.Free.ChooseBasisIndex k A) :
      e.repr (Algebra.TensorProduct.map ((σ.restrictScalars k).toAlgHom) (AlgHom.id k A) z) i =
        σ (e.repr z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]
    | tmul u a =>
      simp only [e, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_algHom,
        AlgEquiv.restrictScalars_apply, Basis.baseChange_repr_tmul]
      exact (map_smul (σ.restrictScalars k).toLinearMap (b.repr a i) u).symm
  have hBase (i : Module.Free.ChooseBasisIndex k A) : ∃ c : K, algebraMap K L c = e.repr x i := by
    have hFix : e.repr x i ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro σ _
      rw [← hCoeff σ, h σ]
    rw [InfiniteGalois.fixedField_bot] at hFix
    exact IntermediateField.mem_bot.mp hFix
  choose c hc using hBase
  refine ⟨∑ i ∈ (e.repr x).support, c i ⊗ₜ[k] b i, ?_⟩
  rw [map_sum]
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change ∑ i ∈ (e.repr x).support, algebraMap K L (c i) ⊗ₜ[k] b i = x
  simp only [hc]
  calc
    _ = ∑ i ∈ (e.repr x).support, e.repr x i • e i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show e i = (1 : L) ⊗ₜ[k] b i from Basis.baseChange_apply L b i,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = x := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using e.linearCombination_repr x

/-- Elementwise fixedness descends the algebra map with its ring operations intact. -/
theorem exists_algHom_tensorCoefficient_of_galoisFixed {B : Type*} [CommRing B] [Algebra k B]
    (f : B →ₐ[k] L ⊗[k] A)
    (h : ∀ σ : L ≃ₐ[K] L,
      (Algebra.TensorProduct.map ((σ.restrictScalars k).toAlgHom) (AlgHom.id k A)).comp f = f) :
    ∃ g : B →ₐ[k] K ⊗[k] A,
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k A)).comp g = f := by
  let j := IsScalarTower.toAlgHom k K L
  let t := Algebra.TensorProduct.map j (AlgHom.id k A)
  have ht : Function.Injective t :=
    TensorProduct.map_injective_of_flat_flat j.toLinearMap (LinearMap.id (R := k) (M := A))
      (algebraMap K L).injective Function.injective_id
  let e := AlgEquiv.ofInjective t ht
  let f' := f.codRestrict t.range fun x =>
    exists_tensorCoefficient_of_galoisFixed (f x) (fun σ => AlgHom.congr_fun (h σ) x)
  refine ⟨e.symm.toAlgHom.comp f', AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f' x))

end EValuesFactorization
