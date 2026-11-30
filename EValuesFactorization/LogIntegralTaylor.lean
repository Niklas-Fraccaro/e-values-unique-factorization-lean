import EValuesFactorization.WideLaurentTaylor
import EValuesFactorization.WideLaurentDerivation
import EValuesFactorization.StrictValueEvaluation
import EValuesFactorization.FormalLogIntegralTranscendence

/-! The formal series of Lemma 16 is the Taylor realization of its
actual strict E-function. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit LaurentPolynomial
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

set_option synthInstance.maxHeartbeats 120000

private theorem exponential_isWide (b : k₀) :
    IsWideEFunction (fun z : ℂ => Complex.exp ((b : ℂ) * z)) := by
  simpa using isWideEFunction_of_strict (algebraic_scalar_exp_isStrictEFunction 1 b)

def wideLaurentExponential (b : k₀) : WidePunctured := restrictWide (exponential_isWide b)

@[simp] theorem wideLaurentExponential_apply (b : k₀) (z : ℂˣ) :
    (wideLaurentExponential b).val z = Complex.exp ((b : ℂ) * z) := rfl

@[simp] theorem wideLaurentExponential_zero : wideLaurentExponential 0 = 1 := by
  apply Subtype.ext
  funext z
  change Complex.exp (((0 : k₀) : ℂ) * z) = 1
  simp

theorem wideLaurentExponential_add (a b : k₀) :
    wideLaurentExponential (a + b) = wideLaurentExponential a * wideLaurentExponential b := by
  apply Subtype.ext
  funext z
  change Complex.exp (((a : ℂ) + (b : ℂ)) * z) =
    Complex.exp ((a : ℂ) * z) * Complex.exp ((b : ℂ) * z)
  rw [add_mul, Complex.exp_add]

theorem wideLaurentExponential_isUnit (b : k₀) : IsUnit (wideLaurentExponential b) := by
  refine isUnit_iff_exists_inv.mpr ⟨wideLaurentExponential (-b), ?_⟩
  rw [← wideLaurentExponential_add, add_neg_cancel, wideLaurentExponential_zero]

theorem wideLaurentExponential_hasStrictNumerator (b : k₀) :
    HasStrictNumerator (wideLaurentExponential b).val := by
  refine ⟨fun z => Complex.exp ((b : ℂ) * z), ?_, 0, fun z => by simp⟩
  simpa using (algebraic_scalar_exp_isStrictEFunction 1 b)

/-- The exponential has a first-order equation with Laurent polynomial
coefficient for the Euler derivation of the PV stage. -/
theorem wideLaurentExponential_euler (b : k₀) :
    wideEulerDerivation (wideLaurentExponential b) =
      puncturedLaurentEmbedding (C b * T 1) * wideLaurentExponential b := by
  have hd : widePuncturedDerivation (wideLaurentExponential b) =
      restrictWide (exponential_isWide b).derivative :=
    widePuncturedDerivation_restrict (exponential_isWide b)
  rw [wideEulerDerivation_apply, hd]
  apply Subtype.ext
  funext z
  change (z : ℂ) * deriv (fun t : ℂ => Complex.exp ((b : ℂ) * t)) (z : ℂ) =
    puncturedEvaluation z (puncturedLaurentEmbedding (C b * T 1) * wideLaurentExponential b)
  rw [map_mul, puncturedLaurentEmbedding_eval, map_mul, eval₂_C, eval₂_T, zpow_one,
    puncturedEvaluation_apply, wideLaurentExponential_apply]
  have h := ((Complex.hasDerivAt_exp ((b : ℂ) * (z : ℂ))).comp (z : ℂ)
    ((hasDerivAt_id (z : ℂ)).const_mul (b : ℂ))).deriv
  rw [show deriv (fun t : ℂ => Complex.exp ((b : ℂ) * t)) (z : ℂ) =
    Complex.exp ((b : ℂ) * z) * ((b : ℂ) * 1) from h]
  change _ = (b : ℂ) * (z : ℂ) * Complex.exp ((b : ℂ) * z)
  ring

@[simp] theorem wideLaurentTaylor_exponential (b : k₀) :
    wideLaurentTaylor (wideLaurentExponential b) = formalLaurentExponential b := by
  have h : HasFactorialExpansion (fun z : ℂ => Complex.exp ((b : ℂ) * z)) (fun n => b ^ n) := by
    intro z
    simpa using algebraic_scalar_exp_hasSum 1 b z
  rw [wideLaurentExponential, wideLaurentTaylor_restrictWide_factorial (exponential_isWide b) h]
  rfl

@[simp] theorem wideLaurentTaylor_logIntegral :
    wideLaurentTaylor (restrictWide logIntegral_isWideEFunction) = formalLogIntegral := by
  rw [wideLaurentTaylor_restrictWide_factorial logIntegral_isWideEFunction
    (stage41_strictSeries_hasSum logIntegralCoefficient_arithmetic)]
  rfl

@[simp] theorem wideLaurentEvaluation_exponential (b : k₀) :
    wideLaurentEvaluation (wideLaurentExponential b) = exponentialToWide (exponentialValue b) := by
  apply Subtype.ext
  change Complex.exp ((b : ℂ) * (1 : ℂ)) = Complex.exp (b : ℂ)
  rw [mul_one]

private theorem laurentRamification_one (s : LaurentSeries kL) :
    stage38_laurentRamification 1 (by decide) s = s := by
  apply HahnSeries.ext
  funext n
  simpa only [Nat.cast_one, one_mul] using stage38_laurentRamification_coeff 1 (by decide) s n

/-- The differential equation for the actual Laurent function of Lemma 16. -/
theorem wideEulerDerivation_logIntegral :
    wideEulerDerivation (restrictWide logIntegral_isWideEFunction) =
      wideLaurentExponential 1 - 1 := by
  have hn : (1 : ℕ) ≠ 0 := by decide
  apply wideRamifiedTaylor_injective 1 hn
  rw [← wideRamifiedTaylor_euler, map_sub, map_one]
  change formalAmbientDerivation (k := kL) 1 hn
    (RatFunc.C (stage38_laurentRamification 1 hn (wideLaurentTaylor (restrictWide logIntegral_isWideEFunction)))) =
      RatFunc.C (stage38_laurentRamification 1 hn (wideLaurentTaylor (wideLaurentExponential 1))) - 1
  rw [laurentRamification_one, laurentRamification_one, wideLaurentTaylor_logIntegral,
    wideLaurentTaylor_exponential, stage17_formalAmbientDerivation_C, Nat.cast_one, inv_one,
    map_one, one_mul, stage17_laurentEuler_eq_coordinate_mul_derivative]
  change RatFunc.C ((HahnSeries.single (1 : ℤ) (1 : k₀)) * laurentOrdinaryDerivation formalLogIntegral) =
    RatFunc.C (formalLaurentExponential (1 : k₀)) - (1 : RatFunc (LaurentSeries k₀))
  rw [← formalLogCoordinate_eq_single, formalLogIntegral_derivative,
    ← mul_div_assoc, mul_div_cancel_left₀ _ formalLogCoordinate_ne_zero]
  let c : LaurentSeries k₀ →+* RatFunc (LaurentSeries k₀) := RatFunc.C
  exact (c.map_sub (formalLaurentExponential (1 : k₀)) 1).trans
    (congrArg (fun x => c (formalLaurentExponential (1 : k₀)) - x) c.map_one)

end

end EValuesFactorization
