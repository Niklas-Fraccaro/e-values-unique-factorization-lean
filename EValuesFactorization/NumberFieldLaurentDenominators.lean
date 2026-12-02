import EValuesFactorization.NumberFieldCoefficientDenominators
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! Common denominators for the coefficients of a Laurent Frobenius frame. -/

noncomputable section

open NumberField Filter
open scoped LaurentSeries Polynomial Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] {d : ℕ}

/-- A coefficient of a Laurent frame or its inverse at degree `s + m`. -/
def laurentUnitCoeff (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ)
    (m : ℕ) (u : Bool × Fin d × Fin d) : K :=
  let Z : Matrix (Fin d) (Fin d) K⸨X⸩ := ↑(if u.1 then Y⁻¹ else Y)
  (Z u.2.1 u.2.2).coeff (s + (m : ℤ))

variable [NumberField K]

@[simp]
theorem finitePlaceLaurentUnit_laurentUnitCoeff (v : FinitePlace K)
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ) (m : ℕ)
    (u : Bool × Fin d × Fin d) :
    laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u =
      finitePlacePadicEmbedding v (laurentUnitCoeff Y s m u) := by
  rcases u with ⟨b, i, j⟩
  cases b <;> simp [laurentUnitCoeff]

/-- Ordinary local coefficient estimates for the Laurent frame and its
inverse give the strict and broad common denominator bounds with respect
to the actual generic defect budget, using the comparison off a finite set. -/
theorem numberField_laurent_denominator_of_local_bounds
    (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X])
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ)
    (hCompare : ∃ (bad : Finset (FinitePlace K)) (C : ℝ), 0 ≤ C ∧ ∀ v ∉ bad,
      numberFieldLaurentOrdinaryDefect Y v ≤ C * numberFieldConnectionDefect T U v)
    (exceptional : Finset (FinitePlace K))
    (A : ℕ) (hA : 0 < A) (γ κ : ℝ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hGood : ∀ n v, v ∉ exceptional → finitePlaceRationalPrime v ≤ A * (n + 1) →
      ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤
        Real.exp (γ * (n + 1 : ℝ) * numberFieldLaurentOrdinaryDefect Y v +
          κ * ((1 + (Nat.log (finitePlaceRationalPrime v) (A * (n + 1)) : ℝ)) *
            Real.log (finitePlaceRationalPrime v : ℝ))))
    (hOutside : ∀ n v, v ∉ exceptional → A * (n + 1) < finitePlaceRationalPrime v →
      ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤ 1)
    (hBad : ∀ v ∈ exceptional, ∃ B : ℝ, 0 ≤ B ∧
      ∀ n m, m ≤ n → ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤
        Real.exp ((n + 1 : ℝ) * B)) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect T U v
    ∃ denom : ℕ → ℕ, (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  classical
  let ordinary := numberFieldLaurentOrdinaryDefect Y
  let generic := numberFieldConnectionDefect T U
  have hOrd (v : FinitePlace K) : 0 ≤ ordinary v := radiusDefect_nonneg 1 _
  have hGen (v : FinitePlace K) : 0 ≤ generic v := radiusDefect_nonneg 1 _
  have hCoefficient := numberField_coefficient_denominator_of_local_bounds
    (laurentUnitCoeff Y s) exceptional ordinary hOrd A hA γ κ hγ hκ
    (by simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using hGood)
    (by simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using hOutside)
    (by simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using hBad)
  obtain ⟨denom, hPos, hIntegral, hStrict, hBroad⟩ := hCoefficient
  obtain ⟨bad, C, hC, hComparison⟩ := hCompare
  let places := finitePlacesUpTo (numberFieldPrimeFiber K)
  refine ⟨denom, hPos, hIntegral, fun h => ?_, fun h => ?_⟩
  · exact hStrict (bounded_defectBudget_of_comparison bad generic ordinary C hC hGen hOrd hComparison places h)
  · exact hBroad (littleO_defectBudget_of_comparison bad generic ordinary C hC hGen hOrd hComparison places h)

end EValuesFactorization
