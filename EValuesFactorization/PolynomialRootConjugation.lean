import EValuesFactorization.GeometricIntegrality
import WideE.HopfPointGroup
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Closed-point conjugation identities for a polynomial root family hold over coefficient extensions. -/

noncomputable section

open scoped TensorProduct Polynomial

namespace EValuesFactorization

open WideE

variable {k H A J : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [IsDomain A] [Algebra.FiniteType k A] [CommRing J] [Algebra k J]

/-- Conjugate a point by opposite parameters of a polynomial root family. -/
def polynomialRootConjugation (γ : H →ₐ[k] k[X]) (t : J) (p : H →ₐ[k] J) : H →ₐ[k] J :=
  hopfPointMul ((Polynomial.aeval t).comp γ)
    (hopfPointMul p ((Polynomial.aeval (-t)).comp γ))

theorem polynomialRootConjugation_postcompose
    {E : Type*} [CommRing E] [Algebra k E] (f : J →ₐ[k] E)
    (γ : H →ₐ[k] k[X]) (t : J) (p : H →ₐ[k] J) :
    f.comp (polynomialRootConjugation γ t p) = polynomialRootConjugation γ (f t) (f.comp p) := by
  simp only [polynomialRootConjugation, hopfPointMul_postcompose, ← AlgHom.comp_assoc,
    ← Polynomial.aeval_algHom, map_neg]

/-- If conjugation by the root family preserves a closed integral subgroup
on algebraic points, the same polynomial conjugation preserves it over
every coefficient algebra. -/
theorem exists_polynomialRootConjugation_of_pointwise
    (σ : H →ₐ[k] A) (hσ : Function.Surjective σ) (γ : H →ₐ[k] k[X])
    (hClosed : ∀ (t : k) (p : A →ₐ[k] k), ∃ q : A →ₐ[k] k,
      q.comp σ = polynomialRootConjugation γ t (p.comp σ))
    (t : J) (p : A →ₐ[k] J) :
    ∃ q : A →ₐ[k] J, q.comp σ = polynomialRootConjugation γ t (p.comp σ) := by
  let T := A ⊗[k] k[X]
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType A T := Algebra.FiniteType.baseChange (R := k) A
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let j : A →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let u := ((Algebra.TensorProduct.includeRight : k[X] →ₐ[k] T) Polynomial.X)
  let g := polynomialRootConjugation γ u (j.comp σ)
  have hKer : RingHom.ker σ.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro a ha
    change g a = 0
    by_contra hb
    obtain ⟨e, he⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hb
    obtain ⟨q, hq⟩ := hClosed (e u) (e.comp j)
    have hEval := AlgHom.congr_fun
      (polynomialRootConjugation_postcompose e γ u (j.comp σ)) a
    have heq : e (g a) = q (σ a) := hEval.trans (AlgHom.congr_fun hq a).symm
    exact he (heq.trans (by rw [show σ a = 0 from ha, map_zero]))
  let q₀ := (Ideal.Quotient.liftₐ _ g hKer).comp
    (Ideal.quotientKerAlgEquivOfSurjective hσ).symm.toAlgHom
  have hq₀ : q₀.comp σ = g := by
    apply AlgHom.ext
    intro a
    change (Ideal.Quotient.liftₐ _ g hKer)
      ((Ideal.quotientKerAlgEquivOfSurjective hσ).symm (σ a)) = g a
    have ha : (Ideal.quotientKerAlgEquivOfSurjective hσ) (Ideal.Quotient.mk _ a) = σ a := rfl
    rw [← ha, AlgEquiv.symm_apply_apply]
    rfl
  let e : T →ₐ[k] J := tensorPoint p (Polynomial.aeval t)
  have ej : e.comp j = p := by
    ext a : 1
    change tensorPoint p (Polynomial.aeval t) (a ⊗ₜ[k] (1 : k[X])) = p a
    rw [tensorPoint_tmul, map_one, mul_one]
  have eu : e u = t := by
    change tensorPoint p (Polynomial.aeval t) ((1 : A) ⊗ₜ[k] Polynomial.X) = t
    rw [tensorPoint_tmul, map_one, one_mul, Polynomial.aeval_X]
  refine ⟨e.comp q₀, ?_⟩
  calc
    (e.comp q₀).comp σ = e.comp (q₀.comp σ) := AlgHom.comp_assoc _ _ _
    _ = e.comp g := by rw [hq₀]
    _ = polynomialRootConjugation γ (e u) (e.comp (j.comp σ)) :=
      polynomialRootConjugation_postcompose e γ u (j.comp σ)
    _ = _ := by rw [eu, ← AlgHom.comp_assoc, ej]

end EValuesFactorization
