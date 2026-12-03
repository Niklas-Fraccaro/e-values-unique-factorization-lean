import EValuesFactorization.NumberFieldLaurentGaugeDefect
import EValuesFactorization.NumberFieldPowerSeriesEulerDenominators
import EValuesFactorization.NumberFieldReciprocalRadius

/-! The original Fourier connection controls the denominators of the normalized ramified frame. -/

noncomputable section

open NumberField Filter
open scoped LaurentSeries Matrix Polynomial PowerSeries Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "PS" => PowerSeries K

/-- In the actual reciprocal Fourier system, removing the Laurent basis
and clearing the remaining equation preserve the strict and broad
denominator bounds controlled by the original Fourier connection. -/
theorem numberField_powerSeries_denominators_of_reciprocalFourierGauge
    (n : ℕ) (hn : n ≠ 0) (B : Matrix ι ι F)
    (T₀ : K[X]) (hT₀ : T₀ ≠ 0) (U₀ : Matrix ι ι K[X])
    (hOriginal : ∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F T₀ * B i j)
    (S₀ T : K[X]) (hS : S₀ ≠ 0) (hT : T.coeff 0 ≠ 0) (U₁ W₁ U : Matrix ι ι K[X])
    (L : (Matrix ι ι (LaurentPolynomial K))ˣ)
    (hEuler : ∀ i j, algebraMap K[X] F (U₁ i j) = algebraMap K[X] F S₀ *
      ((n : K) • rationalFourierEulerMatrix n hn B) i j)
    (hT' : S₀ = Polynomial.X ^ S₀.natTrailingDegree * T)
    (hU' : W₁ = (Polynomial.X : K[X]) ^ S₀.natTrailingDegree • U)
    (hGauge : Polynomial.toLaurent S₀ • L.val.map finiteLaurentEuler +
      L.val * Polynomial.toLaurent.mapMatrix W₁ = Polynomial.toLaurent.mapMatrix U₁ * L.val)
    (Z : (Matrix ι ι PS)ˣ) (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hZ : (T : PS) • (Z.val.map StrictEUnit.powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val) :
    let Y := powerSeriesEulerLaurentUnit Z
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      numberFieldConnectionDefect T₀ U₀ v
    ∃ (s : ℤ) (denom : ℕ → ℕ), (∀ q, 0 < denom q) ∧
      (∀ q m, m ≤ q → ∀ u, IsIntegral ℤ ((denom q : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ C, ∀ q, budget q ≤ C) → ∃ C : ℝ, 1 ≤ C ∧ ∀ q, (denom q : ℝ) ≤ C ^ (q + 1)) ∧
      ((budget =o[atTop] fun q => Real.log (q : ℝ)) →
        ((fun q => Real.log (denom q : ℝ)) =o[atTop] fun q => (q : ℝ) * Real.log (q : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ q, (denom q : ℝ) ≤ C * (q.factorial : ℝ) ^ ε) := by
  have hTNe : T ≠ 0 := fun h => hT (by simp [h])
  apply numberField_powerSeries_denominators_of_dominatedEulerDefect T hT U Z M hNil hZ
  intro v
  have hSame := numberFieldConnectionDefect_eq_of_cancelledLaurentEulerGauge S₀ T hS hTNe
    U₁ W₁ U S₀.natTrailingDegree hT' hU' L hGauge v
  exact hSame.symm.le.trans (finitePlace_rationalFourierEuler_defect_le v n hn B T₀ S₀ hT₀ hS U₀ U₁
    hOriginal hEuler)

end EValuesFactorization
