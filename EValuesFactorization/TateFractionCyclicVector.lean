import EValuesFactorization.DifferentialCompanionGauge
import EValuesFactorization.FractionFieldDerivation
import EValuesFactorization.TateDiskDerivative
import Mathlib.Algebra.CharZero.Infinite

/-! Ordinary differentiation and cyclic rows for meromorphic Tate connections. -/

noncomputable section

open scoped NNReal Polynomial PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

/-- The Tate derivative over the constant field. -/
def ordinaryDerivation : Derivation K (TateDisk K r) (TateDisk K r) where
  toFun := derivative
  map_add' f g := by
    apply taylor_injective r
    simp only [taylor_derivative, map_add]
  map_smul' a f := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    apply taylor_injective r
    simp only [taylor_derivative, map_mul, taylor_algebraMap,
      Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  map_one_eq_zero' := by
    change derivative (1 : TateDisk K r) = 0
    apply taylor_injective r
    rw [taylor_derivative, map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' f g := by
    change derivative (f * g) = f * derivative g + g * derivative f
    apply taylor_injective r
    simp only [taylor_derivative, map_mul, map_add, Derivation.leibniz, smul_eq_mul]

/-- The field of fractions of analytic functions on the closed Tate disk. -/
abbrev Meromorphic (K : Type*) [NormedField K] [IsUltrametricDist K] (r : ℝ≥0) [Fact (0 < r)] :=
  FractionRing (TateDisk K r)

/-- Ordinary differentiation of meromorphic functions on the Tate disk. -/
def meromorphicDerivation : Derivation K (Meromorphic K r) (Meromorphic K r) :=
  derivationFractionField (ordinaryDerivation (K := K) (r := r))

@[simp] theorem meromorphicDerivation_algebraMap (f : TateDisk K r) :
    meromorphicDerivation (algebraMap (TateDisk K r) (Meromorphic K r) f) =
      algebraMap (TateDisk K r) (Meromorphic K r) (derivative f) :=
  derivationFractionField_algebraMap (ordinaryDerivation (K := K) (r := r)) f

/-- The class of the centered coordinate in the meromorphic function field. -/
def meromorphicX : Meromorphic K r :=
  algebraMap (TateDisk K r) (Meromorphic K r) (↑(show GaussPolynomial K r from Polynomial.X) : TateDisk K r)

/-- The centered coordinate is a parameter of derivative one. -/
@[simp] theorem meromorphicDerivation_X : meromorphicDerivation (K := K) (r := r) meromorphicX = 1 := by
  rw [meromorphicX, meromorphicDerivation_algebraMap]
  have h : derivative (↑(show GaussPolynomial K r from Polynomial.X) : TateDisk K r) = 1 := by
    rw [derivative_coe]
    change (↑(show GaussPolynomial K r from (Polynomial.X : K[X]).derivative) : TateDisk K r) = 1
    rw [Polynomial.derivative_X, UniformSpace.Completion.coe_one]
  change algebraMap (TateDisk K r) (Meromorphic K r)
    (derivative (↑(show GaussPolynomial K r from Polynomial.X) : TateDisk K r)) = 1
  rw [h, map_one]

/-- Every finite connection over the meromorphic Tate field has a cyclic row. -/
theorem exists_isUnit_meromorphicCyclicGaugeMatrix [CharZero K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (Meromorphic K r)) :
    ∃ v, IsUnit (differentialCyclicGaugeMatrix (meromorphicDerivation (K := K) (r := r)) A v) := by
  letI : CharZero (Meromorphic K r) :=
    charZero_of_injective_algebraMap (algebraMap K (Meromorphic K r)).injective
  exact exists_isUnit_differentialCyclicGaugeMatrix meromorphicDerivation meromorphicX
    meromorphicDerivation_X A

/-- A positive-rank meromorphic Tate connection admits a companion presentation
over the same fraction field. -/
theorem exists_meromorphicCompanionGauge [CharZero K] {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K r)) :
    ∃ (c : Fin (d + 1) → Meromorphic K r)
      (P : (Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K r))ˣ),
      StrictEUnit.matrixDerivative (meromorphicDerivation (K := K) (r := r)) (↑P) +
        (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K r)) * A =
        differentialCompanionMatrix c * (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K r)) := by
  letI : CharZero (Meromorphic K r) :=
    charZero_of_injective_algebraMap (algebraMap K (Meromorphic K r)).injective
  exact exists_differentialCompanionGauge meromorphicDerivation meromorphicX meromorphicDerivation_X A

end EValuesFactorization.TateDisk
