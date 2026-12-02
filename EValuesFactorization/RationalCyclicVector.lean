import EValuesFactorization.DifferentialCyclicVector
import EValuesFactorization.VisibleRadiusCyclicBasis
import Mathlib.Algebra.CharZero.Infinite

/-! The cyclic vector argument for a rational connection over a field of
characteristic zero. The auxiliary polynomial parameter is specialized at a
translate of the coordinate by a constant. -/

noncomputable section

open Polynomial StrictEUnit Matrix
open scoped NNReal ENNReal

namespace EValuesFactorization

section CyclicVector

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- Every finite rational connection in characteristic zero has a cyclic row. -/
theorem exists_isUnit_rationalCyclicGaugeMatrix (A : Matrix (Fin d) (Fin d) (RatFunc K)) :
    ∃ v, IsUnit (rationalCyclicGaugeMatrix A v) := by
  letI : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  let D : Derivation K (RatFunc K) (RatFunc K) := stage14_rationalOrdinaryDerivation
  have hX : D RatFunc.X = 1 := by
    change stage14_rationalOrdinaryDerivation (RatFunc.X : RatFunc K) = 1
    rw [← RatFunc.algebraMap_X, stage14_rationalOrdinaryDerivation_polynomial, Polynomial.derivative_X, map_one]
  change ∃ v, IsUnit (differentialCyclicGaugeMatrix D A v)
  exact exists_isUnit_differentialCyclicGaugeMatrix D RatFunc.X hX A

end CyclicVector

/-- A fixed rational companion presentation computes the original capped
radius at all positive Gauss radii. -/
theorem exists_rationalCompanionClearing_same_gaussRadius
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K))
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T * A i j) :
    ∃ (c : Fin (d + 1) → RatFunc K) (S : K[X]) (V : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X]),
      S ≠ 0 ∧
      (∀ i j, algebraMap K[X] (RatFunc K) (V i j) =
        algebraMap K[X] (RatFunc K) S * rationalCompanionMatrix c i j) ∧
      ∀ x, gaussPointMatrixCappedRadius T U x = gaussPointMatrixCappedRadius S V x := by
  obtain ⟨v, hV⟩ := exists_isUnit_rationalCyclicGaugeMatrix A
  obtain ⟨c, P, -, hP⟩ := exists_rationalCompanionGauge_of_isUnit A v hV
  let B := rationalCompanionMatrix (K := K) (d := d) c
  obtain ⟨S, hS, V, hClearB⟩ := exists_polynomial_matrix_clearing K (d + 1) B
  exact ⟨c, S, V, hS, hClearB, fun x =>
    gaussPointMatrixCappedRadius_eq_of_rationalGauge x A B T hT U S hS V hClear hClearB P hP⟩

/-- For a rational system in characteristic zero every affine segment in the
visible range has a rational slope of denominator bounded by the rank. -/
theorem visible_log_gaussPointMatrixCappedRadius_affine_slope_of_rational
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K))
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T * A i j)
    {a b slope intercept : ℝ} (hab : a < b)
    (hVisible : ∀ x ∈ Set.Ioo a b, gaussPointMatrixCappedRadius T U x <
      (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (gaussPointMatrixCappedRadius T U x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q := by
  obtain ⟨v, hV⟩ := exists_isUnit_rationalCyclicGaugeMatrix A
  exact visible_log_gaussPointMatrixCappedRadius_affine_slope_of_cyclicRow p A v hV T hT U hClear
    hab hVisible hAffine

end EValuesFactorization
