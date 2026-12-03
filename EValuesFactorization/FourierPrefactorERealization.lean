import EValuesFactorization.ArithmeticLaurentRecognition
import EValuesFactorization.RationalFourierSourceEuler
import EValuesFactorization.LaurentEulerDifferentialSpan
import EValuesFactorization.LaurentMatrixRadiusNormalization

/-! The Fourier arithmetic of the original rows realizes their Laurent prefactor. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial WideE

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "S" => LaurentSeries K
local notation "P" => S[X]
local notation "C" => (HahnSeries.C : K →+* S)
local notation "κ" => WideE.AlgebraicComplex

private theorem shiftedLaurentFactorialCoefficients_eq_originalRow
    (e : K →+* κ) (p : Matrix ι ι P) (i j : ι) (m : ℕ) :
    shiftedLaurentFactorialCoefficients e m ((p i j).coeff 0) = fun (n : ℕ) =>
      e ((n.factorial : K) *
        ((logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j))
          (Pi.single i (LaurentPolynomial.T (m : ℤ)))).coeff (n : ℤ)).coeff 0) := by
  let w : ι → LaurentPolynomial K := Pi.single i (LaurentPolynomial.T (m : ℤ))
  let y (a : ι) := logPolynomialToCoefficientSeries (p a j)
  have hRow : logLaurentRowFunctional y w =
      single (m : ℤ) (1 : K[X]) * y i := by
    change (∑ l, logLaurentPolynomialEmbedding (w l) * y l) = _
    rw [Finset.sum_eq_single i]
    · rw [show w i = LaurentPolynomial.T (m : ℤ) from Pi.single_eq_same i _]
      change logLaurentCoefficientMap (laurentPolynomialToSeries (LaurentPolynomial.T (m : ℤ))) * y i = _
      rw [show laurentPolynomialToSeries (LaurentPolynomial.T (m : ℤ) : LaurentPolynomial K) =
        single (m : ℤ) (1 : K) from laurentPolynomialToSeries_single _ _,
        logLaurentCoefficientMap_single, map_one]
    · intro l _ hl
      rw [show w l = 0 from Pi.single_eq_of_ne hl _, map_zero, zero_mul]
    · simp
  funext n
  change e ((n.factorial : K) * ((p i j).coeff 0).coeff ((n : ℤ) - m)) =
    e ((n.factorial : K) * ((logLaurentRowFunctional y w).coeff (n : ℤ)).coeff 0)
  rw [hRow]
  conv_rhs => rw [show (n : ℤ) = ((n : ℤ) - m) + m by omega, coeff_single_mul_add, one_mul]
  rw [show y i = logPolynomialToCoefficientSeries (p i j) from rfl, logPolynomialToCoefficientSeries_double_coeff]

private theorem exists_laurentDifferentialSpan_of_laurentEuler
    (B : Matrix ι ι (LaurentPolynomial K)) (Y : Matrix ι ι S) (M : Matrix ι ι K)
    (hY : Y.map laurentEuler + Y * C.mapMatrix M = laurentPolynomialToSeries.toRingHom.mapMatrix B * Y) :
    ∃ W : Submodule (RatFunc K) S, FiniteDimensional (RatFunc K) W ∧
      (∀ x ∈ W, laurentOrdinaryDerivation x ∈ W) ∧ ∀ i j, Y i j ∈ W := by
  obtain ⟨m, U, hU⟩ := exists_polynomialMatrix_of_laurent_shift B
  let t : K[X] := Polynomial.X ^ m
  have ht : t ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hX : algebraMap K[X] S t = single (m : ℤ) (1 : K) := by
    change algebraMap K[X] S (Polynomial.X ^ m) = _
    rw [map_pow, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, ofPowerSeries_X]
    simpa using (HahnSeries.single_pow (1 : ℤ) (1 : K) m)
  have hU' :
      (algebraMap K[X] S).mapMatrix U = single (m : ℤ) (1 : K) • laurentPolynomialToSeries.toRingHom.mapMatrix B := by
    refine (Matrix.ext fun i j => Polynomial.algebraMap_hahnSeries_apply ℤ (U i j)).trans hU
  apply exists_laurentDifferentialSpan_of_clearedEuler t ht U Y M
  rw [hX, hU', Matrix.smul_mul, hY]

set_option maxHeartbeats 1000000 in
/-- Arithmetic of the exact source rows and the first two log modes realize
all entries of the source Laurent prefactor in the requested E-class. -/
theorem rationalFourierPrefactor_realization_of_sourceArithmetic
    (A : Matrix ι ι (LaurentPolynomial K)) (a : ι → K) (p : Matrix ι ι P)
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a j)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (Y : Matrix ι ι S) (hZero : Y = p.map fun f => f.coeff 0)
    (N : Matrix ι ι K) (hOne : p.map (fun f => f.coeff 1) = Y * C.mapMatrix N) (e : K →+* κ) :
    let b (j : ι) (v : ι → LaurentPolynomial K) (k n : ℕ) := e ((n.factorial : K) *
      ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v).coeff (n : ℤ)).coeff k)
    ((∀ j v k, HasStrictEArithmetic (b j v k)) →
      ∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = laurentSeriesMap e (Y i j)) ∧
    ((∀ j v k, HasWideEArithmetic (b j v k)) →
      ∀ i j, ∃ u : (⊤ : Subalgebra (LaurentPolynomial κ) WidePunctured),
        wideLaurentTaylor u.val = laurentSeriesMap e (Y i j)) := by
  have hEuler := rationalFourierSourcePrefactor_laurentEuler A a p hSource Y hZero N hOne
  obtain ⟨W, hFinite, hDiff, hMem⟩ := exists_laurentDifferentialSpan_of_laurentEuler _ Y _ hEuler
  letI : FiniteDimensional (RatFunc K) W := hFinite
  have hY (i j : ι) : Y i j = (p i j).coeff 0 :=
    congrArg (fun M : Matrix ι ι S => M i j) hZero
  constructor
  · intro h i j
    let m := (-(Y i j).order).toNat
    have hFloor : -(m : ℤ) ≤ (Y i j).order := by dsimp [m]; omega
    apply exists_strictLaurentEFunction_of_laurentSpan e W hDiff _ (hMem i j) m hFloor
    rw [hY i j, shiftedLaurentFactorialCoefficients_eq_originalRow e p i j m]
    exact h j _ 0
  · intro h i j
    let m := (-(Y i j).order).toNat
    have hFloor : -(m : ℤ) ≤ (Y i j).order := by dsimp [m]; omega
    apply exists_wideLaurentEFunction_of_laurentSpan e W hDiff _ (hMem i j) m hFloor
    rw [hY i j, shiftedLaurentFactorialCoefficients_eq_originalRow e p i j m]
    exact h j _ 0

end EValuesFactorization
