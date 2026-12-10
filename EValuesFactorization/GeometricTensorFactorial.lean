import EValuesFactorization.GeometricStageFactorial
import EValuesFactorization.FiniteTensorFactorRange
import EValuesFactorization.FiniteTensorFactorSplit
import EValuesFactorization.TensorLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Products of finite-type factorial algebras with geometrically factorial factors. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

universe u

variable {k A C : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- A geometrically factorial factor preserves factoriality after tensoring with a
noetherian factorial domain over the algebraically closed ground field. -/
theorem uniqueFactorizationMonoid_tensor_of_geometricallyFactorial
    [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] [IsDomain C] [Algebra.FiniteType k C]
    (hC : ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] C)) :
    UniqueFactorizationMonoid (A ⊗[k] C) := by
  let R := A ⊗[k] C
  let f : A →+* R := algebraMap A R
  let P : Set R := f '' {p | Prime p}
  let M := Submonoid.closure P
  let S := Localization M
  let N := scalarDenominators f
  have hMN : M ≤ N := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero, rfl⟩
  have hN (r : R) (hr : r ∈ N) : IsUnit (algebraMap R S r) := by
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors a
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    have hmem : f s.prod ∈ M := by
      rw [map_multiset_prod]
      apply M.multiset_prod_mem
      intro p hp
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hp
      exact Submonoid.subset_closure ⟨b, hs b hb, rfl⟩
    rw [← hu, map_mul, map_mul]
    exact (IsLocalization.map_units (M := M) S ⟨_, hmem⟩).mul ((u.isUnit.map f).map (algebraMap R S))
  letI : IsLocalization N S := IsLocalization.of_le (M := M) (S := S) N hMN hN
  let e : S ≃+* (FractionRing A ⊗[k] C) :=
    (IsLocalization.algEquiv N S (Localization N)).toRingEquiv.trans
      (scalarLocalizationTensorEquiv (AlgEquiv.refl : (A ⊗[k] C) ≃ₐ[A] R))
  letI : IsDomain S := Function.Injective.isDomain e.toRingHom e.injective
  letI : UniqueFactorizationMonoid S := e.symm.toMulEquiv.uniqueFactorizationMonoid (hC (FractionRing A))
  letI : Algebra.FiniteType A R := Algebra.FiniteType.baseChange (R := k) A
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  apply uniqueFactorizationMonoid_of_localization_primeBoundary (S := S) M P ?_ le_rfl
  rintro _ ⟨p, hp, rfl⟩
  exact prime_tensorProduct_of_field_baseChange (fun _ _ _ => tensorProduct_isDomain_of_isAlgClosed) hp

/-- A geometrically integral, finite-type algebra which is factorial after every field extension. -/
structure GeometricallyFactorial (k C : Type u) [Field k] [IsAlgClosed k]
    [CommRing C] [Algebra k C] : Prop where
  domain : IsDomain C
  finiteType : Algebra.FiniteType k C
  factorial : letI := domain
    ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] C)

namespace GeometricallyFactorial

set_option synthInstance.maxHeartbeats 130000 in
theorem of_equiv (h : GeometricallyFactorial k A) (e : A ≃ₐ[k] C) : GeometricallyFactorial k C := by
  letI := h.domain
  letI : IsDomain C := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  refine ⟨inferInstance, h.finiteType.equiv e, fun K _ _ => ?_⟩
  let eK := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e
  exact eK.toMulEquiv.uniqueFactorizationMonoid (h.factorial K)

theorem ground : GeometricallyFactorial k k := by
  refine ⟨inferInstance, Algebra.FiniteType.self k, fun K _ _ => ?_⟩
  exact (Algebra.TensorProduct.rid k K K).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

theorem mvPolynomial (ι : Type u) [Finite ι] : GeometricallyFactorial k (MvPolynomial ι k) := by
  refine ⟨inferInstance, Algebra.FiniteType.mvPolynomial k ι, fun K _ _ => ?_⟩
  exact (MvPolynomial.algebraTensorAlgEquiv (σ := ι) k K).symm.toMulEquiv.uniqueFactorizationMonoid
    inferInstance

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 130000 in
theorem tensor (hA : GeometricallyFactorial k A) (hC : GeometricallyFactorial k C) :
    GeometricallyFactorial k (A ⊗[k] C) := by
  letI := hA.domain
  letI := hC.domain
  letI := hC.finiteType
  letI : Algebra.FiniteType A (A ⊗[k] C) := Algebra.FiniteType.baseChange (R := k) A
  refine ⟨tensorProduct_isDomain_of_isAlgClosed, Algebra.FiniteType.trans (S := A) hA.finiteType inferInstance,
    fun K _ _ => ?_⟩
  letI := hA.finiteType
  letI : Algebra.FiniteType K (K ⊗[k] A) := Algebra.FiniteType.baseChange (R := k) K
  letI : IsNoetherianRing (K ⊗[k] A) := Algebra.FiniteType.isNoetherianRing K _
  letI := hA.factorial K
  exact (Algebra.TensorProduct.assoc k K A C).toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_tensor_of_geometricallyFactorial hC.factorial)

open scoped Classical in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A finite tensor of geometrically factorial algebras is geometrically factorial,
including the tensor of an empty family. -/
theorem finiteTensor {ι : Type u} [Fintype ι] {D : ι → Type u}
    [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)] (hD : ∀ i, GeometricallyFactorial k (D i)) :
    GeometricallyFactorial k (⨂[k] i, D i) := by
  classical
  generalize he : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp he
    let f : (⨂[k] i, D i) →ₐ[k] k := finiteTensorLift (fun i => isEmptyElim i)
    let e := AlgEquiv.ofBijective f
      ⟨finiteTensorLift_injective_of_isEmpty _, fun a => ⟨algebraMap k _ a, f.commutes a⟩⟩
    exact ground.of_equiv e.symm
  | succ n ih =>
    have hne : 0 < Fintype.card ι := by rw [he]; exact Nat.succ_pos _
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hne
    have hcard : Fintype.card {i : ι // i ≠ j} = n := by
      rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_subtype_eq, he, Nat.succ_sub_one]
    have hRest : GeometricallyFactorial k (⨂[k] i : {i : ι // i ≠ j}, D i.val) :=
      ih (fun i => hD i.val) hcard
    exact ((hD j).tensor hRest).of_equiv (finiteTensorFactorSplit (k := k) (A := D) j).symm

end GeometricallyFactorial

end

end EValuesFactorization
