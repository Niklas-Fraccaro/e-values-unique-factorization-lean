import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Finite

/-! Tensor products of domains over an algebraically closed field are domains.
We specialize finitely many tensor coefficients through the residue field of a maximal ideal. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

variable {k : Type*} [Field k]
variable {A C : Type*} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]

/-- A nonzero element of a finite-type domain over an algebraically closed field survives
at some rational point. -/
theorem exists_algHom_ne_zero_of_finiteType [IsAlgClosed k] [IsDomain A]
    [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₐ[k] k, f a ≠ 0 := by
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hmax : ∃ I : Ideal A, I.IsMaximal ∧ a ∉ I := by
    by_contra! h
    have hj : a ∈ (⊥ : Ideal A).jacobson :=
      Ideal.mem_sInf.mpr fun I hI => h I hI.2
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_noZeroDivisors] at hj
    exact ha hj
  obtain ⟨I, hI, haI⟩ := hmax
  letI : I.IsMaximal := hI
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI : Module.Finite k (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let e : k ≃ₐ[k] A ⧸ I := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ I))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I), ?_⟩
  intro h
  apply haI
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.symm.injective
  change e.symm (Ideal.Quotient.mk I a) = 0 at h
  exact h.trans (map_zero e.symm).symm

/-- A finite family of tensors descends to a common finite-type algebra in the left factor. -/
theorem tensorProduct_exists_finiteType_left {s : Set (A ⊗[k] C)} (hs : s.Finite) :
    ∃ S : Subalgebra k A, Algebra.FiniteType k S ∧
      s ⊆ Set.range (Algebra.TensorProduct.map S.val (AlgHom.id k C)) := by
  obtain ⟨P, hP, hp⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype s hs
  obtain ⟨t, ht, hspan⟩ := Submodule.fg_def.mp hP
  let S := Algebra.adjoin k t
  have hPS : P ≤ S.toSubmodule := by
    rw [← hspan]
    exact Submodule.span_le.mpr Algebra.subset_adjoin
  refine ⟨S, (S.fg_iff_finiteType).mp (Subalgebra.fg_def.mpr ⟨t, ht, rfl⟩), ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := hp hx
  let inc : P →ₗ[k] S := P.inclusion hPS
  refine ⟨inc.rTensor C y, ?_⟩
  have hc : (Algebra.TensorProduct.map S.val (AlgHom.id k C)).toLinearMap.comp
      (inc.rTensor C) = P.subtype.rTensor C :=
    TensorProduct.ext' fun _ _ => rfl
  exact (DFunLike.congr_fun hc y).trans hy

/-- Taking tensor coordinates in a basis of the right factor commutes with base change. -/
theorem tensorProduct_baseChange_repr_map {A' ι : Type*} [CommRing A'] [Algebra k A']
    (b : Basis ι k C) (f : A →ₐ[k] A') (x : A ⊗[k] C) (i : ι) :
    (b.baseChange A').repr (Algebra.TensorProduct.map f (AlgHom.id k C) x) i =
      f ((b.baseChange A).repr x i) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id k C)
  change (b.baseChange A').repr (g x) i = _
  induction x using TensorProduct.induction_on with
  | zero =>
    have hg : g (0 : A ⊗[k] C) = 0 := g.map_zero'
    simp only [hg, LinearEquiv.map_zero, Finsupp.zero_apply]
    exact f.map_zero'.symm
  | tmul a c => simp [g, Algebra.smul_def]
  | add x y hx hy =>
    have hg : g (x + y) = g x + g y := g.map_add' x y
    simp only [hg, LinearEquiv.map_add, Finsupp.add_apply, hx, hy]
    exact (f.map_add' _ _).symm

private theorem exists_tensor_coordinate_ne_zero {ι : Type*} (b : Basis ι k C)
    {x : A ⊗[k] C} (hx : x ≠ 0) : ∃ i, (b.baseChange A).repr x i ≠ 0 := by
  by_contra! h
  apply hx
  apply (b.baseChange A).repr.injective
  rw [LinearEquiv.map_zero]
  exact Finsupp.ext h

private theorem tensorProduct_mul_ne_zero_of_finiteType [IsAlgClosed k] [IsDomain A]
    [IsDomain C] [Algebra.FiniteType k A] {x y : A ⊗[k] C} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  let b := Basis.ofVectorSpace k C
  obtain ⟨i, hi⟩ := exists_tensor_coordinate_ne_zero b hx
  obtain ⟨j, hj⟩ := exists_tensor_coordinate_ne_zero b hy
  obtain ⟨f, hf⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (mul_ne_zero hi hj)
  let g := Algebra.TensorProduct.map f (AlgHom.id k C)
  have hnonzero (z : A ⊗[k] C) (l : Basis.ofVectorSpaceIndex k C)
      (hl : f ((b.baseChange A).repr z l) ≠ 0) : g z ≠ 0 := by
    intro h
    apply hl
    rw [← tensorProduct_baseChange_repr_map b f z l]
    change (b.baseChange k).repr (g z) l = 0
    rw [h, LinearEquiv.map_zero, Finsupp.zero_apply]
  have hmul (a b : A) : f (a * b) = f a * f b := f.map_mul' a b
  have hfx : g x ≠ 0 := hnonzero x i fun h => hf (by rw [hmul, h, zero_mul])
  have hfy : g y ≠ 0 := hnonzero y j fun h => hf (by rw [hmul, h, mul_zero])
  letI : IsDomain (k ⊗[k] C) :=
    Function.Injective.isDomain (Algebra.TensorProduct.lid k C).toRingHom
      (Algebra.TensorProduct.lid k C).injective
  intro hz
  have hg : g (x * y) = g x * g y := g.map_mul' x y
  have hg0 : g (0 : A ⊗[k] C) = 0 := g.map_zero'
  exact mul_ne_zero hfx hfy (by rw [← hg, hz, hg0])

/-- A tensor product of domains over an algebraically closed field is a domain. -/
theorem tensorProduct_isDomain_of_isAlgClosed [IsAlgClosed k] [IsDomain A] [IsDomain C] :
    IsDomain (A ⊗[k] C) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial (A ⊗[k] C)).mpr ⟨⟨?_⟩, ?_⟩
  · intro x y h
    by_contra! hne
    obtain ⟨S, hS, hcover⟩ := tensorProduct_exists_finiteType_left
      (k := k) (s := {x, y}) (by simp)
    letI : Algebra.FiniteType k S := hS
    let g := Algebra.TensorProduct.map S.val (AlgHom.id k C)
    obtain ⟨x', hx'⟩ : ∃ x', g x' = x := hcover (by simp)
    obtain ⟨y', hy'⟩ : ∃ y', g y' = y := hcover (by simp)
    have hg : Function.Injective g := by
      change Function.Injective g.toLinearMap
      have hg' : g.toLinearMap = TensorProduct.map S.val.toLinearMap
          (LinearMap.id : C →ₗ[k] C) := TensorProduct.ext' fun _ _ => rfl
      rw [hg']
      exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective
        Function.injective_id
    have hg0 : g (0 : S ⊗[k] C) = 0 := g.map_zero'
    have hgm : g (x' * y') = g x' * g y' := g.map_mul' x' y'
    have hx'0 : x' ≠ 0 := fun hx0 => hne.1 (by rw [← hx', hx0, hg0])
    have hy'0 : y' ≠ 0 := fun hy0 => hne.2 (by rw [← hy', hy0, hg0])
    exact tensorProduct_mul_ne_zero_of_finiteType hx'0 hy'0
      (hg (by rw [hgm, hx', hy', h, hg0]))
  · exact (Algebra.TensorProduct.includeLeft_injective (S := A)
      (algebraMap k C).injective).nontrivial

/-- If the tensor decomposition has domain target and nonzero left factor, its right factor
embeds into that domain. -/
theorem isDomain_of_tensorDecomposition_right {B E : Type*}
    [CommRing B] [Nontrivial B] [Algebra k B] [CommRing E] [IsDomain E] [Algebra B E]
    (e : (B ⊗[k] C) ≃ₐ[B] E) : IsDomain C := by
  let j : C →ₐ[k] B ⊗[k] C := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k B).injective
  exact Function.Injective.isDomain (e.toRingHom.comp j.toRingHom) (e.injective.comp hj)

end

end EValuesFactorization
