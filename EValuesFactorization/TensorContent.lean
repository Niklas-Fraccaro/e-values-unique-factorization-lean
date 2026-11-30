import EValuesFactorization.Coefficients
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.LatticeFlat
import EValuesFactorization.TensorStages

/-! Multiplicative scalar content for the tensor decomposition in (1). -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

universe u

section Stages

variable {k F C ι : Type u} [Field k] [Field F] [Algebra k F] [CommRing C] [Algebra k C]
  {B A : Subalgebra k F}

private abbrev tensorStageMap (h : A ≤ B) : A ⊗[k] C →ₐ[k] B ⊗[k] C :=
  Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id k C)

private theorem tensorStage_repr (b : Basis ι k C)
    (h : A ≤ B) (z : A ⊗[k] C) (i : ι) :
    (b.baseChange B).repr (tensorStageMap h z) i =
      Subalgebra.inclusion h ((b.baseChange A).repr z i) :=
  tensorProduct_baseChange_repr_map b (Subalgebra.inclusion h) z i

private theorem tensorStage_preimage (b : Basis ι k C)
    (h : A ≤ B) (z : B ⊗[k] C)
    (hz : ∀ i ∈ ((b.baseChange B).repr z).support,
      ((b.baseChange B).repr z i : F) ∈ A) :
    ∃ t, tensorStageMap h t = z := by
  classical
  let j := Subalgebra.inclusion h
  let p := (b.baseChange B).repr z
  have hp : p ∈ Set.range (Finsupp.mapRange j (map_zero j)) := by
    rw [Finsupp.range_mapRange]
    intro i
    by_cases hi : i ∈ p.support
    · exact ⟨⟨p i, hz i hi⟩, rfl⟩
    · exact ⟨0, (map_zero j).trans (Finsupp.not_mem_support_iff.mp hi).symm⟩
  obtain ⟨q, hq⟩ := hp
  refine ⟨(b.baseChange A).repr.symm q, ?_⟩
  apply (b.baseChange B).repr.injective
  apply Finsupp.ext
  intro i
  rw [tensorStage_repr, LinearEquiv.apply_symm_apply]
  exact congrArg (fun f : ι →₀ B => f i) hq

private theorem finite_coefficients_dvd_iff {D : Type u} [CommMonoidWithZero D]
    (p : ι →₀ D) (a : D) : (∀ i, a ∣ p i) ↔ ∀ i ∈ p.support, a ∣ p i := by
  classical
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : i ∈ p.support
  · exact h i hi
  · rw [Finsupp.not_mem_support_iff.mp hi]
    exact dvd_zero _

private theorem exists_tensor_scalar_gcd (b : Basis ι k C)
    (finiteGcd : ∀ s : Finset B, ∃ d : B, ∀ a, a ∣ d ↔ ∀ i ∈ s, a ∣ i)
    (x : B ⊗[k] C) : ∃ d : B, ∀ a : B, algebraMap B (B ⊗[k] C) a ∣ x ↔ a ∣ d := by
  classical
  let p := (b.baseChange B).repr x
  obtain ⟨d, hd⟩ := finiteGcd (p.support.image p)
  refine ⟨d, fun a => ?_⟩
  rw [hd, scalar_dvd_iff_dvd_coefficients (b.baseChange B), finite_coefficients_dvd_iff]
  constructor
  · intro h z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp hz
    exact hzi ▸ h i hi
  · exact fun h i hi => h _ (Finset.mem_image_of_mem _ hi)

private theorem tensorStage_gcd_iff (b : Basis ι k C)
    (h : A ≤ B) [NormalizedGCDMonoid A]
    (stable : ∀ (s : Finset ι) (p : ι → A) (a : B),
      a ∣ Subalgebra.inclusion h (s.gcd p) ↔ ∀ i ∈ s, a ∣ Subalgebra.inclusion h (p i))
    (z : A ⊗[k] C) (a : B) :
    algebraMap B (B ⊗[k] C) a ∣ tensorStageMap h z ↔
      a ∣ Subalgebra.inclusion h (coefficientGcd (b.baseChange A) z) := by
  classical
  rw [scalar_dvd_iff_dvd_coefficients (b.baseChange B)]
  simp only [tensorStage_repr, coefficientGcd]
  rw [stable]
  refine ⟨fun hz i _ => hz i, fun hz i => ?_⟩
  by_cases hi : i ∈ ((b.baseChange A).repr z).support
  · exact hz i hi
  · rw [Finsupp.not_mem_support_iff.mp hi, map_zero]
    exact dvd_zero _

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
private def tensorContentOfStages {J : Type u} (A : J → Subalgebra k F)
    (leB : ∀ j, A j ≤ B)
    (locate : ∀ s : Finset B, ∃ j, ∀ x ∈ s, (x : F) ∈ A j)
    (factorial : ∀ j : J, UniqueFactorizationMonoid (A j))
    (finiteGcd : ∀ s : Finset B, ∃ d : B, ∀ a, a ∣ d ↔ ∀ i ∈ s, a ∣ i)
    (stable : ∀ j : J, ∀ [NormalizedGCDMonoid (A j)] (s : Finset ι) (p : ι → A j) (a : B),
      a ∣ Subalgebra.inclusion (leB j) (s.gcd p) ↔
        ∀ i ∈ s, a ∣ Subalgebra.inclusion (leB j) (p i))
    (hgeo : ∀ (K : Type u) [Field K] [Algebra k K], IsDomain (K ⊗[k] C))
    (b : Basis ι k C) : Content (algebraMap B (B ⊗[k] C)) := by
  classical
  let g (x : B ⊗[k] C) : B := (exists_tensor_scalar_gcd b finiteGcd x).choose
  have hg (x : B ⊗[k] C) (a : B) :
      algebraMap B (B ⊗[k] C) a ∣ x ↔ a ∣ g x :=
    (exists_tensor_scalar_gcd b finiteGcd x).choose_spec a
  refine ⟨g, hg, fun x y => ?_⟩
  let p := (b.baseChange B).repr x
  let q := (b.baseChange B).repr y
  obtain ⟨H, hmem⟩ := locate (p.support.image p ∪ q.support.image q)
  obtain ⟨xH, hx⟩ := tensorStage_preimage b (leB H) x fun i hi =>
    hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨yH, hy⟩ := tensorStage_preimage b (leB H) y fun i hi =>
    hmem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  letI := factorial H
  letI := (inferInstance : Nonempty (NormalizedGCDMonoid (A H))).some
  letI : IsDomain (A H ⊗[k] C) :=
    tensorProduct_isDomain_of_fractionRing (hgeo (FractionRing (A H)))
  let j := Subalgebra.inclusion (leB H)
  let d := coefficientGcd (b.baseChange (A H))
  have hassoc (z : A H ⊗[k] C) :
      Associated (g (tensorStageMap (leB H) z)) (j (d z)) := by
    have h (a : B) : a ∣ g (tensorStageMap (leB H) z) ↔ a ∣ j (d z) :=
      (hg _ a).symm.trans (tensorStage_gcd_iff b (leB H) (stable H) z a)
    exact associated_of_dvd_dvd ((h _).mp (dvd_refl _)) ((h _).mpr (dvd_refl _))
  rw [← hx, ← hy, ← map_mul]
  apply (hassoc (xH * yH)).trans
  have hm := coefficientGcd_mul_of_prime_image (b.baseChange (A H))
    (fun _ => prime_tensorProduct_of_field_baseChange hgeo) xH yH
  have hmap : Associated (j (d (xH * yH))) (j (d xH) * j (d yH)) := by
    rw [← map_mul]
    exact associated_of_dvd_dvd (map_dvd j hm.dvd) (map_dvd j hm.dvd')
  exact hmap.trans ((hassoc xH).symm.mul_mul (hassoc yH).symm)

end Stages

/-- Transport scalar content across a tensor decomposition. -/
def content_of_tensorDecomposition {k B C E : Type*} [Field k] [CommRing B] [CommRing C]
    [CommRing E] [Algebra k B] [Algebra k C] [Algebra B E]
    (e : (B ⊗[k] C) ≃ₐ[B] E) (content : Content (algebraMap B (B ⊗[k] C))) :
    Content (algebraMap B E) where
  value := fun x => content.value (e.symm x)
  dvd_iff x a := by
    rw [← content.dvd_iff]
    constructor
    · intro h
      simpa only [AlgEquiv.commutes] using map_dvd e.symm h
    · intro h
      simpa only [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using map_dvd e h
  mul_associated x y := by
    rw [map_mul]
    exact content.mul_associated (e.symm x) (e.symm y)

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance tensorContentExponentialAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra
local instance tensorContentExponentialModule : Module k₀ B₀ := exponentialAlgebra.algebra.toModule

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- Scalar content of Proposition 11 for the tensor decomposition with a geometrically
integral complementary factor. -/
def exponentialTensorContent {C : Type} [CommRing C] [Algebra k₀ C]
    (hgeo : ∀ (K : Type) [Field K] [Algebra k₀ K], IsDomain (K ⊗[k₀] C)) :
    Content (B := B₀) (E := B₀ ⊗[k₀] C) (algebraMap B₀ (B₀ ⊗[k₀] C)) := by
  classical
  let A (H : {H : AddSubgroup k₀ // H.FG}) := exponentialSubgroupAlgebra H.val
  refine tensorContentOfStages (k := k₀) (F := ℂ) (C := C) (B := B₀)
    (ι := Basis.ofVectorSpaceIndex k₀ C) A (fun H => exponentialSubgroupAlgebra_le H.val)
    ?_ (fun H => exponentialSubgroup_factorial exponentialIndependence H.val H.property)
    (fun s => exists_exponential_finset_gcd s id) ?_ hgeo (Basis.ofVectorSpace k₀ C)
  · intro s
    obtain ⟨H, hH, hz⟩ := exists_fg_exponentialSubgroupAlgebra
      (fun x : {x // x ∈ s} => x.val)
    exact ⟨⟨H, hH⟩, fun x hx => hz ⟨x, hx⟩⟩
  · intro H _ s p a
    exact dvd_exponentialSubgroup_gcd_iff H.property s p a

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- A domain over the algebraic numbers supplies the geometric input to Proposition 11. -/
def exponentialTensorContent_of_isDomain {C : Type} [CommRing C] [IsDomain C] [Algebra k₀ C] :
    Content (B := B₀) (E := B₀ ⊗[k₀] C) (algebraMap B₀ (B₀ ⊗[k₀] C)) := by
  letI : IsAlgClosed k₀ := IsAlgClosure.isAlgClosed ℚ
  exact exponentialTensorContent (fun _ _ _ => tensorProduct_isDomain_of_isAlgClosed)

end

end EValuesFactorization
