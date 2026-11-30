import EValuesFactorization.CoverRealization
import EValuesFactorization.DifferentialCover
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import WideE.LaurentEtaleFiber

/-! Lifting a chosen differential point to the algebraic closure of its germ
field, as an algebraic part of the realization in Proposition 8. -/

open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
  [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]

/-- A chosen point lifts along a faithfully flat finite étale morphism over
an algebraically closed target field. -/
theorem exists_coverPoint_over_algClosed [IsAlgClosed L] (p : R →+* L) :
    ∃ e : S →+* L, e.comp (algebraMap R S) = p := by
  letI : Algebra R L := p.toAlgebra
  let A := L ⊗[R] S
  letI : Nontrivial A := Module.FaithfullyFlat.rTensor_nontrivial R S L
  let E : A ≃ₐ[L] ((A →ₐ[L] L) → L) := WideE.etalePointProductEquiv
  have hn : Nonempty (A →ₐ[L] L) := by
    by_contra h
    haveI : IsEmpty (A →ₐ[L] L) := not_nonempty_iff.mp h
    exact (not_subsingleton A) (E.injective.subsingleton)
  obtain ⟨v⟩ := hn
  let i : S →ₐ[R] A := Algebra.TensorProduct.includeRight
  refine ⟨v.toRingHom.comp i.toRingHom, RingHom.ext fun x => ?_⟩
  change v (i (algebraMap R S x)) = p x
  rw [i.commutes, IsScalarTower.algebraMap_apply R L A, v.commutes]
  rfl

/-- Given the lower differential germ point, an étale lift admits a
compatible, injective evaluation in the algebraic closure of the germ field. -/
theorem exists_differentialCoverPoint_in_algClosure [Nontrivial R] [IsDomain S]
    [Module.Finite R S] [CharZero L] (p : R →+* L)
    (δ : Derivation ℤ R R) (d : Derivation ℤ L L)
    (hp : ∀ x, d (p x) = p (δ x))
    (hsimple : ∀ I : Ideal R, (∀ x ∈ I, δ x ∈ I) → I ≠ ⊥ → I = ⊤) :
    ∃ (D : Derivation ℤ S S) (d' : Derivation ℤ (AlgebraicClosure L) (AlgebraicClosure L))
        (e : S →+* AlgebraicClosure L),
      (∀ x, D (algebraMap R S x) = algebraMap R S (δ x)) ∧
      (∀ z, d' (algebraMap L (AlgebraicClosure L) z) = algebraMap L (AlgebraicClosure L) (d z)) ∧
      e.comp (algebraMap R S) = (algebraMap L (AlgebraicClosure L)).comp p ∧
      (∀ x, d' (e x) = e (D x)) ∧ Function.Injective e := by
  let E := AlgebraicClosure L
  let π := algebraMap L E
  letI : Algebra.FormallyEtale L E := Algebra.FormallyEtale.of_isSeparable L E
  obtain ⟨D, hD, _⟩ := existsUnique_derivation_of_formallyEtale (S := S) δ
  obtain ⟨dE, hdE, _⟩ := existsUnique_derivation_of_formallyEtale (S := E) d
  obtain ⟨e, he⟩ := exists_coverPoint_over_algClosed (S := S) (π.comp p)
  have hrestrict (x : R) : e (algebraMap R S x) = π (p x) := DFunLike.congr_fun he x
  have hde : ∀ x, dE (e x) = e (D x) := by
    apply differential_compatibility_of_unramified (R := R)
    intro x
    rw [hrestrict, hdE, hp, hD, hrestrict]
  letI : Differential R := ⟨δ⟩
  letI : Differential S := ⟨D⟩
  letI : DifferentialAlgebra R S := ⟨hD⟩
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hSimp := eq_top_of_differentialIdeal_of_integral (S := S) hsimple
  exact ⟨D, dE, e, hD, hdE, he, hde, injective_differential_evaluation e D dE hde hSimp⟩

end EValuesFactorization
