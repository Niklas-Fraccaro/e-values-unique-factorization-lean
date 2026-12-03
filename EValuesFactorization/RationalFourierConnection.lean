import EValuesFactorization.GenericFourierQuotient
import EValuesFactorization.LaurentCoefficientDerivation
import EValuesFactorization.LaurentWeylConnection
import Stage14RationalOrdinaryDerivation

/-! The Fourier quotient and its differentiated parameter for a Laurent connection. -/

noncomputable section

open LaurentPolynomial StrictEUnit
open scoped Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι]

local notation "F" => RatFunc K
local notation "P" => LaurentPolynomial F
local notation "V" => ι → P

private abbrev parameterDerivation : Derivation K F F := stage14_rationalOrdinaryDerivation

private abbrev laurentParameterDerivation : Derivation K P P :=
  laurentCoefficientDerivation parameterDerivation

/-- Extend the Laurent matrix coefficients by constants in the Fourier parameter. -/
def rationalFourierMatrix (A : Matrix ι ι (LaurentPolynomial K)) : Matrix ι ι P :=
  A.map (mapLaurentPolynomialCoefficients (algebraMap K F))

/-- The relation presenting the Fourier connection over the rational parameter field. -/
abbrev rationalFourierRelation (A : Matrix ι ι (LaurentPolynomial K)) : Module.End F V :=
  fourierRelationOperator (laurentConnectionOperator (rationalFourierMatrix A)) RatFunc.X

/-- The rational vector space of the Fourier connection. -/
abbrev RationalFourierSpace (A : Matrix ι ι (LaurentPolynomial K)) :=
  GenericFourierSpace (laurentConnectionOperator (rationalFourierMatrix A)) RatFunc.X

private def parameterOperator : Module.End K V :=
  LinearMap.pi fun i => (laurentParameterDerivation (K := K)).toLinearMap.comp
    (LinearMap.proj (R := K) (φ := fun _ : ι => P) i)

private theorem parameterOperator_smul (c : F) (v : V) :
    parameterOperator (c • v) = c • parameterOperator v + parameterDerivation c • v := by
  funext i
  apply Finsupp.ext
  intro n
  change parameterDerivation (c * v i n) =
    c * parameterDerivation (v i n) + parameterDerivation c * v i n
  simpa only [smul_eq_mul, mul_comm] using (parameterDerivation (K := K)).leibniz c (v i n)

private theorem parameterDerivation_X : parameterDerivation (RatFunc.X : F) = 1 := by
  change stage14_rationalOrdinaryDerivation (RatFunc.X : F) = 1
  rw [← RatFunc.algebraMap_X, stage14_rationalOrdinaryDerivation_polynomial,
    Polynomial.derivative_X, map_one]

private theorem laurentParameterDerivation_commutes (p : P) :
    laurentParameterDerivation (finiteLaurentDerivation p) =
      finiteLaurentDerivation (laurentParameterDerivation p) := by
  apply Finsupp.ext
  intro n
  simp only [laurentCoefficientDerivation_apply, finiteLaurentDerivation_coeff,
    Derivation.leibniz, smul_eq_mul, Derivation.map_intCast, mul_zero, add_zero]

private theorem parameterOperator_commutes (A : Matrix ι ι (LaurentPolynomial K)) (v : V) :
    parameterOperator (laurentConnectionOperator (rationalFourierMatrix A) v) =
      laurentConnectionOperator (rationalFourierMatrix A) (parameterOperator v) := by
  have hConst (i j : ι) : laurentParameterDerivation (rationalFourierMatrix A i j) = 0 := by
    apply Finsupp.ext
    intro n
    change parameterDerivation (algebraMap K F (A i j n)) = 0
    exact Derivation.map_algebraMap _ _
  funext i
  change laurentParameterDerivation (finiteLaurentDerivation (v i) + (rationalFourierMatrix A *ᵥ v) i) =
    finiteLaurentDerivation (laurentParameterDerivation (v i)) +
      (rationalFourierMatrix A *ᵥ fun j => laurentParameterDerivation (v j)) i
  rw [map_add, laurentParameterDerivation_commutes]
  congr 1
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, hConst, mul_zero, add_zero]

/-- Differentiate the rational Fourier connection with respect to its new coordinate. -/
def rationalFourierDifferentiation (A : Matrix ι ι (LaurentPolynomial K)) :
    Module.End K (RationalFourierSpace A) :=
  genericFourierDifferentiation
    (laurentConnectionOperator (rationalFourierMatrix A)) laurentCoordinateOperator
    parameterDerivation parameterOperator RatFunc.X parameterDerivation_X
    (fun v => LinearMap.congr_fun (laurentConnection_coordinate_commutation (rationalFourierMatrix A)) v)
    (parameterOperator_commutes A) parameterOperator_smul

@[simp] theorem rationalFourierDifferentiation_mk (A : Matrix ι ι (LaurentPolynomial K)) (v : V) :
    rationalFourierDifferentiation A (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (parameterOperator v + laurentCoordinateOperator v) := rfl

theorem rationalFourierDifferentiation_smul (A : Matrix ι ι (LaurentPolynomial K))
    (c : F) (v : RationalFourierSpace A) :
    rationalFourierDifferentiation A (c • v) =
      c • rationalFourierDifferentiation A v + parameterDerivation c • v :=
  genericFourierDifferentiation_smul
    (laurentConnectionOperator (rationalFourierMatrix A)) laurentCoordinateOperator
    parameterDerivation parameterOperator RatFunc.X parameterDerivation_X
    (fun v => LinearMap.congr_fun (laurentConnection_coordinate_commutation (rationalFourierMatrix A)) v)
    (parameterOperator_commutes A) parameterOperator_smul c v

/-- On original Laurent vectors the Fourier derivative comes from
multiplication by the original coordinate. The lifted coefficients are constant
with respect to the new parameter. -/
theorem rationalFourierDifferentiation_mk_constantCoefficients
    (A : Matrix ι ι (LaurentPolynomial K)) (v : ι → LaurentPolynomial K) :
    rationalFourierDifferentiation A
      (Submodule.Quotient.mk (fun i => mapLaurentPolynomialCoefficients (algebraMap K F) (v i))) =
    Submodule.Quotient.mk (fun i =>
      mapLaurentPolynomialCoefficients (algebraMap K F) (laurentCoordinateOperator v i)) := by
  let e := mapLaurentPolynomialCoefficients (algebraMap K F)
  let u : V := fun i => e (v i)
  have hParam : parameterOperator (K := K) u = 0 := by
    funext i
    apply Finsupp.ext
    intro n
    change parameterDerivation (algebraMap K F (v i n)) = 0
    exact (parameterDerivation (K := K)).map_algebraMap (v i n)
  have hCoord : laurentCoordinateOperator u = fun i => e (laurentCoordinateOperator v i) := by
    have hX : e (T 1 : LaurentPolynomial K) = T (R := F) 1 := by
      simpa only [map_one, map_one, one_mul] using
        mapLaurentPolynomialCoefficients_C_mul_T (algebraMap K F) 1 1
    funext i
    change T 1 * e (v i) = e (T 1 * v i)
    rw [map_mul, hX]
  rw [rationalFourierDifferentiation_mk]
  change Submodule.Quotient.mk (parameterOperator (K := K) u + laurentCoordinateOperator u) = _
  rw [hParam, zero_add, hCoord]

end EValuesFactorization
