import EValuesFactorization.NumberFieldFourierSourceArithmeticIff

/-! Arithmetic of the original source entries from a common profile of log-mode radii. -/

noncomputable section

open Filter NumberField StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix Polynomial ENNReal Asymptotics Classical

namespace EValuesFactorization

variable {K b : Type*} [Field K] [NumberField K] [Fintype b] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "P" => (LaurentSeries K)[X]

/-- A good-place lower radius for every source log mode transfers its
strict or broad summed budget to the factorial-normalized source rows. -/
theorem rationalFourierSourceArithmetic_of_logModeRadiusBudget
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (classOf : ι → b) (a : b → ℚ)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (hNoninteger : ∀ (k : b) (r : ℤ), a k ≠ (r : ℚ))
    (p : Matrix ι ι P) (hp : IsUnit (p.map fun f => f.coeff 0))
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (e : K →ₐ[ℚ] AlgebraicComplex)
    (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞)
    (hPos : ∀ v ∉ bad, 0 < R v)
    (hModes : ∀ v ∉ bad, ∀ k : ℕ, R v ≤ matrixLaurentRadius
      (p.map fun f => laurentSeriesMap (finitePlacePadicEmbedding v) (f.coeff k))) :
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
    let coeff (j : ι) (w : ι → LaurentPolynomial K) (t n : ℕ) :=
      e ((n.factorial : K) *
        ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) w).coeff
          (n : ℤ)).coeff t)
    ((∃ C, ∀ q, budget q ≤ C) → ∀ j w t, HasStrictEArithmetic (coeff j w t)) ∧
      ((budget =o[atTop] fun q => Real.log (q : ℝ)) →
        ∀ j w t, WideE.HasWideEArithmetic (coeff j w t)) := by
  obtain ⟨_, T, U, _, _, _, ⟨D, exceptional, hCompare⟩, hStrict, hWide⟩ :=
    exists_arithmetic_iff_of_rationalFourierSourceFrame
      A hRank classOf a hDistinct hNoninteger p hp hSource e
  let sourceDefect (v : FinitePlace K) :=
    fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
  let fourierDefect := numberFieldConnectionDefect T U
  have hNonnegative (v : FinitePlace K) : 0 ≤ sourceDefect v := by
    by_cases hz : R v = 0
    · simp [sourceDefect, hz, fourierOrdinaryRadiusDefect, cappedFourierOrdinaryRadius]
    · exact fourierOrdinaryRadiusDefect_nonneg _ (pos_iff_ne_zero.mpr hz)
  have hBound (v : FinitePlace K) (hv : v ∉ bad ∪ exceptional) :
      fourierDefect v ≤ (1 + (D : ℝ)) * sourceDefect v := by
    have hv₀ : v ∉ bad := fun h => hv (Finset.mem_union.mpr (Or.inl h))
    have hv₁ : v ∉ exceptional := fun h => hv (Finset.mem_union.mpr (Or.inr h))
    exact hCompare v hv₁ (hPos v hv₀) (hModes v hv₀)
  let places := finitePlacesUpTo (numberFieldPrimeFiber K)
  refine ⟨fun h => hStrict.mp ?_, fun h => hWide.mp ?_⟩
  · exact bounded_defectBudget_of_comparison (bad ∪ exceptional) sourceDefect fourierDefect
      (1 + (D : ℝ)) (by positivity) hNonnegative (fun _ => radiusDefect_nonneg _ _) hBound
      places h
  · exact littleO_defectBudget_of_comparison (bad ∪ exceptional) sourceDefect fourierDefect
      (1 + (D : ℝ)) (by positivity) hNonnegative (fun _ => radiusDefect_nonneg _ _) hBound
      places h

end EValuesFactorization
