import EValuesFactorization.NumberFieldActualFourierSourceRadius
import EValuesFactorization.NumberFieldLaurentInverseRadius
import EValuesFactorization.RationalFourierSourceEuler

/-! The exact Fourier budget controls the ordinary radii of the lower Laurent frame. -/

noncomputable section

open Filter HahnSeries NumberField StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries Polynomial ENNReal Asymptotics Classical

namespace EValuesFactorization

variable {K b : Type*} [Field K] [NumberField K] [Fintype b] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "P" => S[X]

/-- Mode zero of the original source frame gives the Laurent prefactor.
Its inverse has the same unit-capped radius off a finite set of places. -/
theorem exists_rationalFourierLaurentMatrixRadiusBudget
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (classOf : ι → b) (a : b → ℚ)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (hNoninteger : ∀ (k : b) (r : ℤ), a k ≠ (r : ℚ))
    (p : Matrix ι ι P)
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (Y : (Matrix ι ι S)ˣ) (hPrefactor : Y.val = p.map fun f => f.coeff 0)
    (N : Matrix ι ι K)
    (hModeOne : p.map (fun f => f.coeff 1) = Y.val * (HahnSeries.C : K →+* S).mapMatrix N) :
    ∃ (basis : Basis ι F (RationalFourierSpace A)) (T₀ : K[X]) (U₀ : Matrix ι ι K[X])
      (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞),
      T₀ ≠ 0 ∧
      (∀ i, ∃ v : ι → LaurentPolynomial K,
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      (∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F T₀ *
        basis.repr (rationalFourierDifferentiation A (basis i)) j) ∧
      (∀ v, 0 < R v ∧ R v ≤ 1) ∧
      (∀ v ∉ bad, R v ≤ min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∉ bad,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v) ≤
          C * numberFieldConnectionDefect T₀ U₀ v) ∧
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        numberFieldConnectionDefect T₀ U₀ v
      let sourceBudget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
      ((∃ B, ∀ q, budget q ≤ B) → ∃ B, ∀ q, sourceBudget q ≤ B) ∧
      (budget =o[atTop] (fun n => Real.log (n : ℝ)) → sourceBudget =o[atTop] (fun n => Real.log (n : ℝ))) ∧
      (∀ e : K →ₐ[ℚ] AlgebraicComplex,
        let coeff (j : ι) (w : ι → LaurentPolynomial K) (t n : ℕ) :=
          e ((n.factorial : K) *
            ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) w).coeff
              (n : ℤ)).coeff t)
        ((∀ j w t, HasStrictEArithmetic (coeff j w t)) → ∃ B, ∀ q, sourceBudget q ≤ B) ∧
        ((∀ j w t, WideE.HasWideEArithmetic (coeff j w t)) → sourceBudget =o[atTop] fun n => Real.log (n : ℝ))) := by
  have hp : IsUnit (p.map fun f => f.coeff 0) := hPrefactor ▸ Y.isUnit
  let w (i : ι) : ι → LaurentPolynomial K := Pi.single i 1
  obtain ⟨basis, T₀, U₀, bad, R, hT, hBasis, hOriginal, hR, hModes, hDefect, hStrict, hWide, hArithmetic⟩ :=
    exists_rationalFourierSourceRadiusBudget_with_arithmetic
      A hRank classOf a hDistinct hNoninteger p hp hSource w
  let U := (LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ
  let M := Matrix.diagonal (fun j => (a (classOf j) : K)) + N
  have hEuler : algebraMap K[X] S 1 •
        (Y.val.map laurentEuler + Y.val * (HahnSeries.C : K →+* S).mapMatrix M) =
      laurentPolynomialToSeries.toRingHom.mapMatrix U * Y.val := by
    rw [map_one, one_smul]
    exact rationalFourierSourcePrefactor_laurentEuler A (fun j => (a (classOf j) : K)) p
      hSource Y.val hPrefactor N hModeOne
  refine ⟨basis, T₀, U₀, bad, R, hT, hBasis, hOriginal, hR, ?_, hDefect, hStrict, hWide, ?_⟩
  · intro v hv
    have hF : R v ≤ matrixLaurentRadius (finitePlaceLaurentUnit v Y).val := by
      apply le_iInf
      intro i
      apply le_iInf
      intro j
      change R v ≤ powerSeriesRadius (laurentPowerTail ((finitePlaceLaurentUnit v Y).val i j) 0)
      rw [laurentPowerTail]
      have h := hModes v hv i j 0
      simpa only [w, logLaurentRowFunctional_single, logPolynomialToCoefficientSeries_double_coeff,
        zero_add, finitePlaceLaurentUnit_coeff, hPrefactor, Matrix.map_apply] using h
    have hInverse := finitePlace_capped_laurentRadii_eq_of_cleared_euler_of_laurentNumerator
      v 1 U Y M hEuler (by simp [finitePlacePolynomial]) (by
        intro n
        by_cases hn : n = 0 <;> simp [finitePlacePolynomial, Polynomial.coeff_one, hn])
    have hBoth := hInverse.symm ▸ le_min (hR v).2 hF
    exact hBoth.trans (min_le_right _ _)
  · intro e
    obtain ⟨hArithStrict, hArithWide⟩ := hArithmetic e
    exact ⟨fun h => hStrict (hArithStrict h), fun h => hWide (hArithWide h)⟩

end EValuesFactorization
