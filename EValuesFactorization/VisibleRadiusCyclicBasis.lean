import EValuesFactorization.DifferentialCompanionGauge
import EValuesFactorization.GenericRationalGauge
import EValuesFactorization.VisibleGenericRadiusSlopes

/-! A cyclic row presents the original rational system as a companion
system. The capped radius and its visible slope can then be transported. -/

noncomputable section

open Polynomial StrictEUnit Matrix
open scoped NNReal ENNReal

namespace EValuesFactorization

section CyclicMatrix

variable {K : Type*} [Field K] {d : ℕ}

/-- The connection on rows associated with the equation `Y' = A Y`. -/
def rationalConnectionRow (A : Matrix (Fin d) (Fin d) (RatFunc K)) (v : Fin d → RatFunc K) :
    Fin d → RatFunc K := fun j => stage14_rationalOrdinaryDerivation (v j) + (v ᵥ* A) j

/-- The matrix of successive derivatives of a row under the given connection. -/
def rationalCyclicGaugeMatrix (A : Matrix (Fin d) (Fin d) (RatFunc K)) (v : Fin d → RatFunc K) :
    Matrix (Fin d) (Fin d) (RatFunc K) := fun i j => (rationalConnectionRow A)^[i.val] v j

/-- An invertible matrix of successive rows changes the equation to the
companion form. Its last row is obtained from the next connection iterate. -/
theorem exists_rationalCompanionGauge_of_isUnit (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K))
    (v : Fin (d + 1) → RatFunc K) (hV : IsUnit (rationalCyclicGaugeMatrix A v)) :
    ∃ (c : Fin (d + 1) → RatFunc K) (P : (Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K))ˣ),
      (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K)) = rationalCyclicGaugeMatrix A v ∧
      matrixDerivative stage14_rationalOrdinaryDerivation (↑P) + (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K)) * A =
        rationalCompanionMatrix (K := K) (d := d) c *
          (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K)) := by
  exact exists_differentialCompanionGauge_of_isUnit stage14_rationalOrdinaryDerivation A v hV

end CyclicMatrix

section Slopes

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

/-- The rank bound on the denominator of a visible slope carries over to
the original clearing whenever the rational system admits a cyclic row. -/
theorem visible_log_gaussPointMatrixCappedRadius_affine_slope_of_cyclicRow
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K))
    (v : Fin (d + 1) → RatFunc K) (hV : IsUnit (rationalCyclicGaugeMatrix A v))
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T * A i j)
    {a b slope intercept : ℝ} (hab : a < b)
    (hVisible : ∀ x ∈ Set.Ioo a b, gaussPointMatrixCappedRadius T U x <
      (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (gaussPointMatrixCappedRadius T U x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q := by
  obtain ⟨c, P, -, hP⟩ := exists_rationalCompanionGauge_of_isUnit A v hV
  let B := rationalCompanionMatrix (K := K) (d := d) c
  obtain ⟨S, hS, V, hClearB⟩ := exists_polynomial_matrix_clearing K (d + 1) B
  have hRadius (x : ℝ) : gaussPointMatrixCappedRadius T U x = gaussPointMatrixCappedRadius S V x :=
    gaussPointMatrixCappedRadius_eq_of_rationalGauge x A B T hT U S hS V hClear hClearB P hP
  exact visible_log_gaussPointMatrixCappedRadius_affine_slope p c S hS V hClearB hab
    (fun x hx => hRadius x ▸ hVisible x hx) (fun x hx => hRadius x ▸ hAffine x hx)

end Slopes

end EValuesFactorization
