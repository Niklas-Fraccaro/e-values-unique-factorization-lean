import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.HopfAlgebra.Basic

/-! Rational operations over the lower group extend through a normal integral cover. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

section IntegralMap

variable {k A S B E : Type*} [CommRing k] [CommRing A] [CommRing S] [CommRing B]
  [IsIntegrallyClosed B] [Field E] [Algebra B E] [IsFractionRing B E]
  [Algebra k A] [Algebra k S] [Algebra k B] [Algebra k E] [IsScalarTower k B E]
  [Algebra A S] [Algebra.IsIntegral A S]

/-- A rational map from an integral cover into the fraction field of a
normal domain is regular if its restriction to the base is regular. -/
theorem existsUnique_regularMap_of_integral_extension
    (f : A →ₐ[k] B) (g : S →ₐ[k] E)
    (h : (algebraMap B E).comp f.toRingHom = g.toRingHom.comp (algebraMap A S)) :
    ∃! g' : S →ₐ[k] B, (IsScalarTower.toAlgHom k B E).comp g' = g := by
  let j := IsScalarTower.toAlgHom k B E
  let e := AlgEquiv.ofInjective j (IsFractionRing.injective B E)
  let g₀ := g.codRestrict j.range fun x =>
    IsIntegrallyClosed.algebraMap_eq_of_integral
      ((Algebra.IsIntegral.isIntegral (R := A) x).map_of_comp_eq f.toRingHom g.toRingHom h)
  let g' := e.symm.toAlgHom.comp g₀
  have hg : j.comp g' = g := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (g₀ x))
  refine ⟨g', hg, fun u hu => ?_⟩
  ext x
  apply IsFractionRing.injective B E
  exact (AlgHom.congr_fun hu x).trans (AlgHom.congr_fun hg x).symm

end IntegralMap

section Multiplication

variable {k A S : Type*} [CommRing k] [CommRing A] [CommRing S] [Bialgebra k A] [Algebra k S]
  [Algebra A S] [IsScalarTower k A S] [Algebra.IsIntegral A S]
  [IsDomain (S ⊗[k] S)] [IsIntegrallyClosed (S ⊗[k] S)]
  {J : Type*} [Field J] [Algebra (S ⊗[k] S) J] [IsFractionRing (S ⊗[k] S) J]
  [Algebra k J] [IsScalarTower k (S ⊗[k] S) J]

/-- The rational multiplication of an integral cover extends uniquely to
its regular multiplication, when it lifts the lower comultiplication. -/
theorem existsUnique_regularComultiplication_of_integral_cover
    (Δ : S →ₐ[k] J)
    (hΔ : (algebraMap (S ⊗[k] S) J).comp
        (((Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A S) (IsScalarTower.toAlgHom k A S)).comp
          (Bialgebra.comulAlgHom k A)).toRingHom) = Δ.toRingHom.comp (algebraMap A S)) :
    ∃! Δ' : S →ₐ[k] S ⊗[k] S, (IsScalarTower.toAlgHom k (S ⊗[k] S) J).comp Δ' = Δ :=
  existsUnique_regularMap_of_integral_extension _ Δ hΔ

end Multiplication
end EValuesFactorization
