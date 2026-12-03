import EValuesFactorization.IdentityComponentCharacters
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import WideE.HopfConnectedDomain

/-! Projection to an identity component preserves dominance of finite flat maps from domains. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k A P : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A]
  [CommRing P] [HopfAlgebra k P] [Algebra.FiniteType k P]

private theorem flat_injective_of_isDomain {R S : Type u}
    [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S]
    (f : R →+* S) (hFlat : f.Flat) : Injective f := by
  letI : Algebra R S := f.toAlgebra
  letI : Module.Flat R S := hFlat
  intro x y hxy
  apply sub_eq_zero.mp
  let a := x - y
  have ha : f a = 0 := by rw [show a = x - y from rfl, map_sub, hxy, sub_self]
  by_contra ha₀
  let μ : R →ₗ[R] R := a • LinearMap.id
  have hμ : Injective μ := by
    intro r s he
    exact mul_left_cancel₀ ha₀ he
  let e := TensorProduct.lid R S
  have hTensor := Module.Flat.rTensor_preserves_injective_linearMap (M := S) μ hμ
  have hz : (μ.rTensor S) ((1 : R) ⊗ₜ[R] (1 : S)) = (μ.rTensor S) 0 := by
    apply e.injective
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero, map_zero]
    change (a * 1) • (1 : S) = 0
    rw [mul_one, Algebra.smul_def]
    change f a * 1 = 0
    rw [ha, zero_mul]
  have hOne := congrArg e (hTensor hz)
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at hOne
  exact one_ne_zero hOne

set_option maxHeartbeats 850000 in
/-- The literal identity-component Hopf projection of a finite flat map from
an integral group is finite and injective on coordinates. -/
theorem finite_injective_identityComponentProjection
    (G : ComponentHopfPresentation k P) (r : A →ₐc[k] P)
    (hFin : (r : A →ₐ[k] P).toRingHom.Finite) (hFlat : (r : A →ₐ[k] P).toRingHom.Flat) :
    letI : HopfAlgebra k G.IdentityComponent := G.identityHopf
    let r' := (identityComponentCharacterProjection G).comp r
    (r' : A →ₐ[k] G.IdentityComponent).toRingHom.Finite ∧ Injective r' := by
  let I := G.IdentityComponent
  letI : HopfAlgebra k I := G.identityHopf
  let π := identityComponentCharacterProjection G
  let r' := π.comp r
  letI : Algebra P I := inferInstanceAs (Algebra P G.IdentityComponent)
  let d := G.idempotent G.identityIndex
  letI : Fintype G.Index := G.index_finite
  letI : IsLocalization.Away d I :=
    IsLocalization.Away.quotient_of_isIdempotentElem (G.complete.idem G.identityIndex)
  have hAlgebra : (π : P →ₐ[k] I).toRingHom = algebraMap P I := rfl
  have hπFlat : (π : P →ₐ[k] I).toRingHom.Flat := hAlgebra.symm ▸
    (flat_algebraMap_iff.mpr (IsLocalization.flat I (Submonoid.powers d)))
  have hπFin : (π : P →ₐ[k] I).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ G.identityQuotient_surjective
  have hNontrivial : Nontrivial I := (Bialgebra.counitAlgHom k I).toRingHom.domain_nontrivial
  letI := hNontrivial
  exact ⟨hπFin.comp hFin, flat_injective_of_isDomain (r' : A →ₐ[k] I).toRingHom (hFlat.comp hπFlat)⟩

end

end EValuesFactorization
