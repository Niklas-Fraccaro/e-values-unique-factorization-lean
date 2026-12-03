import EValuesFactorization.FourierLogBlockEquiv
import EValuesFactorization.RationalFourierExpansion
import EValuesFactorization.RationalFourierSolutionLift
import GeneralizedLogOrdinaryProduct
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Transformed logarithmic solution functionals factor through the rational connection. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries (Polynomial K)

theorem logLaurentCoefficientMap_single (n : ℤ) (c : K) :
    logLaurentCoefficientMap (single n c : LaurentSeries K) = single n (Polynomial.C c) :=
  HahnSeries.map_single (Polynomial.C : K →+* Polynomial K).toZeroHom

/-- Rational functions of the transformed coordinate act on logarithmic
Laurent series by expansion in the reciprocal variable. -/
def rationalFourierLogAlgebra : Algebra (RatFunc K) L :=
  (logLaurentCoefficientMap.comp rationalFourierExpansion.toRingHom).toAlgebra

attribute [local instance] rationalFourierLogAlgebra

local instance : IsScalarTower K (RatFunc K) L where
  smul_assoc c q s := by
    change logLaurentCoefficientMap (rationalFourierExpansion (c • q)) * s =
      c • (logLaurentCoefficientMap (rationalFourierExpansion q) * s)
    rw [RatFunc.smul_eq_C_mul, map_mul, map_mul, ← RatFunc.algebraMap_eq_C,
      rationalFourierExpansion.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      logLaurentCoefficientMap_single, laurentCoefficient_smul_eq_mul, mul_assoc]

private theorem rationalFourierParameter_smul (s : L) :
    (RatFunc.X : RatFunc K) • s = logSourceZ s := by
  change logLaurentCoefficientMap (rationalFourierExpansion (RatFunc.X : RatFunc K)) * s = _
  rw [rationalFourierExpansion_X, logLaurentCoefficientMap_single, map_one]
  rfl

variable [CharZero K]

/-- Fourier-transform an original solution functional in a nonintegral
logarithmic block and extend it uniquely to the actual rational quotient. -/
theorem existsUnique_rationalFourier_logSolution
    (A : Matrix ι ι (LaurentPolynomial K)) (a : K) (ha : ∀ n : ℤ, a ≠ (n : K))
    (s : (ι → LaurentPolynomial K) →ₗ[K] L)
    (hs : ∀ v, s (laurentConnectionOperator A v) = -(logTargetNegativeDerivative a (s v))) :
    ∃! q : RationalFourierSpace A →ₗ[RatFunc K] L, ∀ v,
      q ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) =
        fourierLogBlockEquiv a ha (s v) := by
  let e := fourierLogBlockEquiv a ha
  apply existsUnique_rationalFourier_solutionLift A (e.toLinearMap.comp s)
  intro v
  change e (s (laurentConnectionOperator A v)) = -((RatFunc.X : RatFunc K) • e (s v))
  rw [hs, map_neg, rationalFourierParameter_smul]
  exact congrArg Neg.neg (fourierLogBlockEquiv_negDerivative a ha (s v))

end EValuesFactorization
