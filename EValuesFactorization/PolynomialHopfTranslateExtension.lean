import WideE.GaloisInflation
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial translation identities over the base field hold over every coefficient algebra. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Polynomial

variable {k H A : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A]

omit [CharZero k] in
private theorem postcompose_constantPolynomialPoint (f : k[X] →ₐ[k] A) (a : H →ₐ[k] k) :
    f.comp ((Algebra.ofId k k[X]).comp a) = (Algebra.ofId k A).comp a :=
  AlgHom.ext fun x => f.commutes (a x)

/-- A polynomial point which is the left and right translate of a second
polynomial point over the base field has the same identity after extending
coefficients. In particular this applies to conjugation by a constant Weyl representative. -/
theorem polynomialHopfTranslate_over_extension
    (p q : H →ₐ[k] k) (γ δ : H →ₐ[k] k[X])
    (h : ∀ t : k, (Polynomial.aeval t).comp δ =
      hopfPointMul (hopfPointMul p ((Polynomial.aeval t).comp γ)) q)
    (t : A) :
    (Polynomial.aeval t).comp δ =
      hopfPointMul
        (hopfPointMul ((Algebra.ofId k A).comp p) ((Polynomial.aeval t).comp γ))
        ((Algebra.ofId k A).comp q) := by
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  let δ' := hopfPointMul (hopfPointMul ((Algebra.ofId k k[X]).comp p) γ)
    ((Algebra.ofId k k[X]).comp q)
  have hPoly : δ = δ' := by
    apply AlgHom.ext
    intro a
    apply Polynomial.funext
    intro s
    have h' : (Polynomial.aeval s).comp δ = (Polynomial.aeval s).comp δ' := by
      simp only [δ', hopfPointMul_postcompose, postcompose_constantPolynomialPoint]
      exact h s
    exact AlgHom.congr_fun h' a
  rw [hPoly]
  simp only [δ', hopfPointMul_postcompose, postcompose_constantPolynomialPoint]

end

end EValuesFactorization
