import EValuesFactorization.TateLaurentPolynomialEval
import EValuesFactorization.WeylFourier
import LaurentEulerDerivation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A Laurent polynomial connection is an actual Weyl module. -/

noncomputable section

open StrictEUnit LaurentPolynomial
open scoped Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Euler differentiation on the Laurent polynomial ring, with the same
embedding into the formal Laurent field as the Frobenius matrices. -/
def finiteLaurentEulerDerivation : Derivation K (LaurentPolynomial K) (LaurentPolynomial K) where
  toFun := finiteLaurentEuler
  map_add' a b := by
    apply laurentPolynomialToSeries_injective
    simp only [map_add, laurentPolynomialToSeries_finiteLaurentEuler, ← laurentEulerLinear_apply]
  map_smul' c a := by
    apply laurentPolynomialToSeries_injective
    have hMap (x : LaurentPolynomial K) :
        laurentPolynomialToSeries (c • x) = c • laurentPolynomialToSeries x := by
      rw [Algebra.smul_def c x, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
        HahnSeries.C_mul_eq_smul]
    change laurentPolynomialToSeries (finiteLaurentEuler (c • a)) =
      laurentPolynomialToSeries (c • finiteLaurentEuler a)
    simp only [laurentPolynomialToSeries_finiteLaurentEuler, hMap, ← laurentEulerLinear_apply, map_smul]
  map_one_eq_zero' := by
    change finiteLaurentEuler (1 : LaurentPolynomial K) = 0
    apply laurentPolynomialToSeries_injective
    simp only [laurentPolynomialToSeries_finiteLaurentEuler, map_one, map_zero]
    exact (laurentEulerDerivation (k := K)).map_one_eq_zero
  leibniz' a b := by
    change finiteLaurentEuler (a * b) = a * finiteLaurentEuler b + b * finiteLaurentEuler a
    apply laurentPolynomialToSeries_injective
    simp only [laurentPolynomialToSeries_finiteLaurentEuler, map_add, map_mul, laurentEuler_mul]
    ac_rfl

theorem finiteLaurentEuler_T (n : ℤ) :
    finiteLaurentEuler (T n : LaurentPolynomial K) = C (n : K) * T n := by
  rw [← single_eq_C_mul_T]
  apply Finsupp.ext
  intro m
  change (finiteLaurentEuler (T n : LaurentPolynomial K)) m = Finsupp.single n (n : K) m
  rw [finiteLaurentEuler, Finsupp.onFinset_apply, T_apply, Finsupp.single_apply]
  by_cases h : n = m
  · subst m
    simp
  · simp [h]

/-- Ordinary differentiation is Euler differentiation divided by the unit coordinate. -/
def finiteLaurentDerivation : Derivation K (LaurentPolynomial K) (LaurentPolynomial K) :=
  (T (-1) : LaurentPolynomial K) • finiteLaurentEulerDerivation (K := K)

theorem finiteLaurentDerivation_T (n : ℤ) :
    finiteLaurentDerivation (T n : LaurentPolynomial K) = C (n : K) * T (n - 1) := by
  change (T (-1) : LaurentPolynomial K) * finiteLaurentEuler (T n) = _
  rw [finiteLaurentEuler_T, mul_left_comm, ← T_add, sub_eq_add_neg, add_comm (-1)]

@[simp] theorem finiteLaurentDerivation_coordinate :
    finiteLaurentDerivation (T 1 : LaurentPolynomial K) = 1 := by
  rw [finiteLaurentDerivation_T]
  simp

/-- The derivative shifts the coefficient index by one. -/
theorem finiteLaurentDerivation_coeff (f : LaurentPolynomial K) (n : ℤ) :
    finiteLaurentDerivation f n = (↑(n + 1) : K) * f (n + 1) := by
  change ((T (-1) : LaurentPolynomial K) * finiteLaurentEuler f) n = _
  rw [← StrictEUnit.laurentPolynomialToSeries_coeff, map_mul,
    laurentPolynomialToSeries_finiteLaurentEuler,
    show laurentPolynomialToSeries (T (-1) : LaurentPolynomial K) =
      HahnSeries.single (-1 : ℤ) (1 : K) from laurentPolynomialToSeries_single (-1) 1]
  conv_lhs => arg 2; rw [show n = (n + 1) + (-1) by omega]
  rw [HahnSeries.coeff_single_mul_add, one_mul, laurentEuler_coeff,
    StrictEUnit.laurentPolynomialToSeries_coeff]

local notation "V" => ι → LaurentPolynomial K

/-- Multiplication by the Laurent variable on the free coefficient module. -/
def laurentCoordinateOperator : Module.End K V where
  toFun v i := T 1 * v i
  map_add' v w := by ext i; simp only [Pi.add_apply, mul_add]
  map_smul' c v := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, mul_left_comm]

/-- The derivative plus the given Laurent connection matrix in the chosen basis. -/
def laurentConnectionOperator (A : Matrix ι ι (LaurentPolynomial K)) : Module.End K V :=
  (LinearMap.pi fun i => finiteLaurentDerivation.toLinearMap.comp (LinearMap.proj i)) +
    A.mulVecLin.restrictScalars K

theorem laurentConnectionOperator_apply (A : Matrix ι ι (LaurentPolynomial K)) (v : V) (i : ι) :
    laurentConnectionOperator A v i = finiteLaurentDerivation (v i) + (A *ᵥ v) i := rfl

theorem laurentConnection_coordinate_commutation (A : Matrix ι ι (LaurentPolynomial K)) :
    laurentConnectionOperator A * laurentCoordinateOperator =
      laurentCoordinateOperator * laurentConnectionOperator A + 1 := by
  apply LinearMap.ext
  intro v
  funext i
  change finiteLaurentDerivation (T 1 * v i) + (A *ᵥ ((T 1 : LaurentPolynomial K) • v)) i =
     T 1 * (finiteLaurentDerivation (v i) + (A *ᵥ v) i) + v i
  rw [Derivation.leibniz, finiteLaurentDerivation_coordinate, Matrix.mulVec_smul]
  simp only [smul_eq_mul, mul_one, Pi.smul_apply, mul_add]
  abel

/-- The literal Weyl-algebra action on the Laurent connection. -/
def laurentWeylAction (A : Matrix ι ι (LaurentPolynomial K)) : WeylAlgebra K →ₐ[K] Module.End K V :=
  WeylAlgebra.lift K laurentCoordinateOperator (laurentConnectionOperator A)
    (laurentConnection_coordinate_commutation A)

/-- The Fourier transform keeps the coefficient vector space and lets the
new multiplication coordinate act by the original derivative with a sign. -/
def fourierLaurentWeylAction (A : Matrix ι ι (LaurentPolynomial K)) :
    WeylAlgebra K →ₐ[K] Module.End K V :=
  (laurentWeylAction A).comp (WeylAlgebra.fourier K).toAlgHom

@[simp] theorem fourierLaurentWeylAction_z (A : Matrix ι ι (LaurentPolynomial K)) :
    fourierLaurentWeylAction A (WeylAlgebra.z K) = -laurentConnectionOperator A := by
  simp [fourierLaurentWeylAction, laurentWeylAction]

@[simp] theorem fourierLaurentWeylAction_differentiation (A : Matrix ι ι (LaurentPolynomial K)) :
    fourierLaurentWeylAction A (WeylAlgebra.differentiation K) = laurentCoordinateOperator := by
  simp [fourierLaurentWeylAction, laurentWeylAction]

end EValuesFactorization
