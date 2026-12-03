import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Field automorphisms lifting translations preserve integral closure. -/

noncomputable section

namespace EValuesFactorization

variable {k A L : Type*} [CommRing k] [CommRing A] [CommRing L]
  [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]

/-- An automorphism of the containing ring lifting an automorphism of the
base restricts to the normalization. -/
def normalizationAutomorphism (t : A ≃ₐ[k] A) (e : L ≃ₐ[k] L)
    (he : ∀ a : A, e (algebraMap A L a) = algebraMap A L (t a)) :
    integralClosure A L ≃ₐ[k] integralClosure A L := by
  have h (x : L) (hx : IsIntegral A x) : IsIntegral A (e x) :=
    hx.map_of_comp_eq t.toRingHom e.toRingHom (RingHom.ext fun a => (he a).symm)
  have he' (a : A) : e.symm (algebraMap A L a) = algebraMap A L (t.symm a) := by
    apply e.injective
    rw [e.apply_symm_apply, he, t.apply_symm_apply]
  have h' (x : L) (hx : IsIntegral A x) : IsIntegral A (e.symm x) :=
    hx.map_of_comp_eq t.symm.toRingHom e.symm.toRingHom (RingHom.ext fun a => (he' a).symm)
  exact
    { toFun := fun x => ⟨e x.val, h x.val x.property⟩
      invFun := fun x => ⟨e.symm x.val, h' x.val x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (e.map_mul x.val y.val)
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val)
      commutes' := fun c => Subtype.ext (e.commutes c) }

@[simp] theorem normalizationAutomorphism_coe
    (t : A ≃ₐ[k] A) (e : L ≃ₐ[k] L)
    (he : ∀ a : A, e (algebraMap A L a) = algebraMap A L (t a)) (s : integralClosure A L) :
    (normalizationAutomorphism t e he s).val = e s.val := rfl

end EValuesFactorization
