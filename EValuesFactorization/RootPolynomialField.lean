import WideE.HopfMatrixExponential
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial root points act by the same finite exponential over every coefficient field. -/

noncomputable section

open scoped Matrix Polynomial

namespace EValuesFactorization

open WideE

variable {k J H ι : Type*} [Field k] [CharZero k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [Algebra k H] [Fintype ι] [DecidableEq ι]

/-- The finite exponential of a nilpotent matrix over the polynomial ring
evaluates to the actual nilpotent exponential after extending coefficients. -/
theorem polynomialMatrixExponential_eval_over_field
    (N : Matrix ι ι k) (hN : IsNilpotent N) (t : J) :
    (polynomialMatrixExponential N).map (Polynomial.aeval t) =
      IsNilpotent.exp (t • N.map (algebraMap k J)) := by
  let e := Polynomial.aeval (R := k) t
  change e.toRingHom.mapMatrix (polynomialMatrixExponential N) = _
  rw [polynomialMatrixExponential,
    IsNilpotent.map_exp ((hN.map (algebraMap k k[X]).mapMatrix).smul Polynomial.X)]
  congr 1
  ext i j : 1
  change e (Polynomial.X * algebraMap k k[X] (N i j)) = t * algebraMap k J (N i j)
  rw [map_mul, Polynomial.aeval_X, e.commutes]

/-- A polynomial root family whose values have the prescribed exponential
matrix over the ground field has that same matrix over any extension field. -/
theorem rootPolynomial_matrix_over_field
    (U : Matrix ι ι H) (γ : H →ₐ[k] k[X]) (N : Matrix ι ι k) (hN : IsNilpotent N)
    (hγ : ∀ t : k, U.map ((Polynomial.aeval t).comp γ) = IsNilpotent.exp (t • N)) (t : J) :
    U.map ((Polynomial.aeval t).comp γ) = IsNilpotent.exp (t • N.map (algebraMap k J)) := by
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  have hM : U.map γ = polynomialMatrixExponential N := by
    ext i j : 1
    apply Polynomial.funext
    intro t
    have h := (hγ t).trans (polynomialMatrixExponential_eval N hN t).symm
    simpa only [Matrix.map_apply, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using
      congrArg (fun M : Matrix ι ι k => M i j) h
  change (U.map γ).map (Polynomial.aeval t) = _
  rw [hM, polynomialMatrixExponential_eval_over_field N hN]

end EValuesFactorization
