import EValuesFactorization.IntegralDominantMap
import EValuesFactorization.PolynomialTensorRight
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.TensorProduct.Finite

/-! The original logarithm stays transcendental over the proper quotient
and over each domain finite over it. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct Polynomial

set_option maxHeartbeats 850000 in
/-- Translations by all scalars fixing the coefficients force polynomial
evaluation at the translated element to be injective. -/
theorem polynomial_eval₂_injective_of_translations
    {k A P : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [CommRing P] [IsDomain P] [Algebra k P]
    (i : A →ₐ[k] P) (hi : Injective i) (x : P)
    (hShift : ∀ t : k, ∃ σ : P →ₐ[k] P, σ.comp i = i ∧ σ x = x + algebraMap k P t) :
    Injective (Polynomial.eval₂RingHom i.toRingHom x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Polynomial.map_injective i.toRingHom hi
  rw [Polynomial.map_zero]
  apply Polynomial.eq_of_infinite_eval_eq
  have hInf : Set.Infinite (Set.range fun t : k => x + algebraMap k P t) :=
    Set.infinite_range_of_injective (fun a b h =>
      (algebraMap k P).injective (add_left_cancel h))
  apply hInf.mono
  rintro _ ⟨t, rfl⟩
  obtain ⟨σ, hσ, ht⟩ := hShift t
  have he : σ.toRingHom.comp (Polynomial.eval₂RingHom i.toRingHom x) =
      Polynomial.eval₂RingHom i.toRingHom (x + algebraMap k P t) := by
    apply Polynomial.ringHom_ext
    · intro a
      change σ ((Polynomial.C a).eval₂ i.toRingHom x) =
        (Polynomial.C a).eval₂ i.toRingHom (x + algebraMap k P t)
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
      exact AlgHom.congr_fun hσ a
    · change σ ((Polynomial.X : A[X]).eval₂ i.toRingHom x) =
        (Polynomial.X : A[X]).eval₂ i.toRingHom (x + algebraMap k P t)
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X, ht]
  change (f.map i.toRingHom).eval (x + algebraMap k P t) = (0 : P[X]).eval _
  rw [Polynomial.eval_map, Polynomial.eval_zero]
  exact (RingHom.congr_fun he f).symm.trans (hf ▸ map_zero σ)

set_option maxHeartbeats 1500000 in
/-- Injective polynomial evaluation extends along a finite coefficient
extension when the enlarged coefficient ring is a domain. -/
theorem polynomial_eval₂_injective_of_finite_coefficients
    {A B P : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [CommRing P] (b : B →+* P) (x : P)
    (hEval : Injective (Polynomial.eval₂RingHom (b.comp (algebraMap A B)) x)) :
    Injective (Polynomial.eval₂RingHom b x) := by
  let e : A[X] ⊗[A] B ≃+* B[X] :=
    (Algebra.TensorProduct.comm A A[X] B).toRingEquiv.trans
      ((polynomialTensorRightEquiv (R := A) (A := B) (B := A)).toRingEquiv.trans
        (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid A B B)).toRingEquiv)
  let F : A[X] ⊗[A] B →+* P := (Polynomial.eval₂RingHom b x).comp e.toRingHom
  letI : IsDomain (A[X] ⊗[A] B) := Function.Injective.isDomain e.toRingHom e.injective
  letI : Module.Finite A[X] (A[X] ⊗[A] B) := inferInstance
  letI : Algebra.IsIntegral A[X] (A[X] ⊗[A] B) :=
    Algebra.IsIntegral.of_finite A[X] (A[X] ⊗[A] B)
  have hF : F.comp (algebraMap A[X] (A[X] ⊗[A] B)) =
      Polynomial.eval₂RingHom (b.comp (algebraMap A B)) x := by
    apply Polynomial.ringHom_ext
    · intro a
      have he : e ((Polynomial.C a : A[X]) ⊗ₜ[A] (1 : B)) =
          Polynomial.C (algebraMap A B a) := by
        change (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid A B B))
          (polynomialTensorRightEquiv ((1 : B) ⊗ₜ[A] Polynomial.C a)) = _
        rw [polynomialTensorRightEquiv_tmul_C]
        change (Polynomial.C ((1 : B) ⊗ₜ[A] a)).map (Algebra.TensorProduct.rid A B B).toRingHom = _
        rw [Polynomial.map_C]
        change Polynomial.C ((Algebra.TensorProduct.rid A B B) ((1 : B) ⊗ₜ[A] a)) = _
        rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
      change (e ((Polynomial.C a : A[X]) ⊗ₜ[A] (1 : B))).eval₂ b x =
        (Polynomial.C a : A[X]).eval₂ (b.comp (algebraMap A B)) x
      rw [he, Polynomial.eval₂_C, Polynomial.eval₂_C]
      rfl
    · have he : e ((Polynomial.X : A[X]) ⊗ₜ[A] (1 : B)) = Polynomial.X := by
        change (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid A B B))
          (polynomialTensorRightEquiv ((1 : B) ⊗ₜ[A] (Polynomial.X : A[X]))) = _
        rw [polynomialTensorRightEquiv_one_tmul_X]
        exact Polynomial.map_X _
      change (e ((Polynomial.X : A[X]) ⊗ₜ[A] (1 : B))).eval₂ b x =
        (Polynomial.X : A[X]).eval₂ (b.comp (algebraMap A B)) x
      rw [he, Polynomial.eval₂_X, Polynomial.eval₂_X]
  have hInj : Injective F := ringHom_injective_of_integral_of_base_injective F (hF.symm ▸ hEval)
  intro x₁ x₂ h
  exact e.symm.injective (hInj (show F (e.symm x₁) = F (e.symm x₂) by
    change (Polynomial.eval₂RingHom b x) (e (e.symm x₁)) =
      (Polynomial.eval₂RingHom b x) (e (e.symm x₂))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h))

end

end EValuesFactorization
