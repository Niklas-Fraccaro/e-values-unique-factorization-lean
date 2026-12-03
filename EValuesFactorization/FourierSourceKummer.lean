import EValuesFactorization.FourierExponentShift
import EValuesFactorization.RationalFourierLogRow

/-! A Kummer twist changes the Laurent connection and all source exponents together. -/

noncomputable section

open HahnSeries StrictEUnit LaurentPolynomial
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι b : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype b]

local notation "L" => LaurentSeries (Polynomial K)
local notation "P" => LaurentPolynomial K

def fourierKummerTwist (c : K) (A : Matrix ι ι P) : Matrix ι ι P :=
  A + Matrix.scalar ι (LaurentPolynomial.C c * T (-1))

private theorem logLaurentPolynomialEmbedding_kummer (c : K) :
    logLaurentPolynomialEmbedding (LaurentPolynomial.C c * T (-1)) =
      single (-1 : ℤ) (Polynomial.C c) := by
  have hC : laurentPolynomialToSeries (LaurentPolynomial.C c) = single (0 : ℤ) c := by
    rw [LaurentPolynomial.C_eq_algebraMap, laurentPolynomialToSeries.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  have hT : laurentPolynomialToSeries (T (-1) : P) = single (-1 : ℤ) (1 : K) :=
    laurentPolynomialToSeries_single (-1) 1
  change logLaurentCoefficientMap (laurentPolynomialToSeries (LaurentPolynomial.C c * T (-1))) = _
  rw [map_mul, hC, hT, single_mul_single, zero_add, mul_one, logLaurentCoefficientMap_single]

private theorem generalizedLogOrdinaryDerivative_add_exponent (a c : K) (s : L) :
    generalizedLogOrdinaryDerivative (a + c) s = generalizedLogOrdinaryDerivative a s +
      single (-1 : ℤ) (Polynomial.C c) * s := by
  have hScale : (single (-1 : ℤ) (1 : Polynomial K) : L) * (c • s) =
      single (-1 : ℤ) (Polynomial.C c) * s := by
    rw [laurentCoefficient_smul_eq_mul, ← mul_assoc, single_mul_single, add_zero, one_mul]
  have hAdd : (a + c) • s = a • s + c • s := by
    have hSingle : (single (0 : ℤ) (Polynomial.C a + Polynomial.C c) : L) =
        single (0 : ℤ) (Polynomial.C a) + single (0 : ℤ) (Polynomial.C c) :=
      map_add (single.addMonoidHom (0 : ℤ)) _ _
    simp only [laurentCoefficient_smul_eq_mul, map_add, hSingle, add_mul]
  simp only [generalizedLogOrdinaryDerivative, twistedLogCoefficientEuler_formula, hAdd]
  rw [← add_assoc, mul_add, hScale]

/-- Every polynomial-log source frame can be moved to nonintegral exponents
by the same scalar twist of its Laurent differential equation. -/
theorem exists_nonintegral_fourierKummerTwist
    (A : Matrix ι ι P) (a : b → ℚ) (classOf : ι → b) (y : ι → ι → L)
    (hY : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K) (y j i) =
      (y j ᵥ* A.map logLaurentPolynomialEmbedding) i) :
    ∃ c : ℚ, (∀ (k : b) (r : ℤ), ((a k + c : ℚ) : K) ≠ (r : K)) ∧
      ∀ j i, generalizedLogOrdinaryDerivative ((a (classOf j) + c : ℚ) : K) (y j i) =
        (y j ᵥ* (fourierKummerTwist (c : K) A).map logLaurentPolynomialEmbedding) i := by
  obtain ⟨c, _, _, hNoninteger⟩ := exists_nonintegral_fourierExponentShift a
  refine ⟨c, ?_, ?_⟩
  · intro k r h
    exact hNoninteger k r (by exact_mod_cast h)
  intro j i
  have hScalar : (Matrix.scalar ι (LaurentPolynomial.C (c : K) * T (-1))).map logLaurentPolynomialEmbedding =
      Matrix.scalar ι (single (-1 : ℤ) (Polynomial.C (c : K))) := by
    apply Matrix.ext
    intro u v
    by_cases h : u = v
    · subst v
      simp [Matrix.scalar_apply, logLaurentPolynomialEmbedding_kummer]
    · simp [Matrix.scalar_apply, h]
  have hTwist : (fourierKummerTwist (c : K) A).map logLaurentPolynomialEmbedding =
      A.map logLaurentPolynomialEmbedding + Matrix.scalar ι (single (-1 : ℤ) (Polynomial.C (c : K))) := by
    change logLaurentPolynomialEmbedding.mapMatrix
      (A + Matrix.scalar ι (LaurentPolynomial.C (c : K) * T (-1))) = _
    rw [map_add]
    exact congrArg (A.map logLaurentPolynomialEmbedding + ·) hScalar
  rw [Rat.cast_add, generalizedLogOrdinaryDerivative_add_exponent, hY, hTwist,
    Matrix.vecMul_add, Matrix.scalar_apply, Matrix.vecMul_diagonal_const]
  exact congrArg (fun z => (y j ᵥ* A.map logLaurentPolynomialEmbedding) i + z) (mul_comm _ _)

end EValuesFactorization
