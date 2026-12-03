import EValuesFactorization.FourierPrefactorERealization
import EValuesFactorization.NumberFieldCoverLogModeRadii
import EValuesFactorization.NumberFieldFourierSourceArithmeticFromRadii
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! A common finite-place radius budget realizes the original Fourier prefactor. -/

noncomputable section

open Filter NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial ENNReal Asymptotics Classical WideE

namespace EValuesFactorization

variable {K b : Type*} [Field K] [NumberField K] [Fintype b] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "S" => LaurentSeries K
local notation "hahnC" => (HahnSeries.C : K →+* LaurentSeries K)
local notation "κ" => WideE.AlgebraicComplex

local instance coverPrefactorRealizationCharZero : CharZero S :=
  charZero_of_injective_algebraMap (algebraMap K S).injective

set_option maxHeartbeats 1600000 in
/-- The strict or broad radius budget for a literal Laurent–log source
frame yields actual Laurent E-functions with its prescribed coefficients. -/
theorem rationalFourierPrefactor_realization_of_radiusBudget
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional (RatFunc K) (RationalFourierSpace A) ∧
      Module.finrank (RatFunc K) (RationalFourierSpace A) = Fintype.card ι)
    (classOf : ι → b) (a : b → ℚ)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (hNoninteger : ∀ (k : b) (r : ℤ), a k ≠ (r : ℚ))
    (p : Matrix ι ι S[X]) (Y : (Matrix ι ι S)ˣ) (N : Matrix ι ι K) (hNil : IsNilpotent N)
    (hFrame : p = Y.val.map Polynomial.C * finiteLogMatrixExponential ((hahnC).mapMatrix N))
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (e : K →ₐ[ℚ] κ) (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞)
    (hPos : ∀ v ∉ bad, 0 < R v)
    (hRadius : ∀ v ∉ bad, R v ≤ matrixLaurentRadius (finitePlaceLaurentUnit v Y).val) :
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
    ((∃ Z, ∀ q, budget q ≤ Z) →
      ∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Y.val i j)) ∧
    ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
      ∀ i j, ∃ u : (⊤ : Subalgebra (LaurentPolynomial κ) WidePunctured),
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Y.val i j)) := by
  have hCoeff (n : ℕ) :
      p.map (fun f => f.coeff n) = Y.val * (hahnC).mapMatrix ((n.factorial : K)⁻¹ • N ^ n) := by
    rw [hFrame]
    exact sourceLogFrame_coeff_of_finiteLogMatrixExponential Y.val N hNil n
  have hZero : p.map (fun f => f.coeff 0) = Y.val := by
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, map_one, mul_one] using hCoeff 0
  have hOne : p.map (fun f => f.coeff 1) = Y.val * (hahnC).mapMatrix N := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] using hCoeff 1
  have hModes (v : FinitePlace K) (hv : v ∉ bad) (n : ℕ) :
      R v ≤ matrixLaurentRadius (p.map fun f => laurentSeriesMap (finitePlacePadicEmbedding v) (f.coeff n)) :=
    (hRadius v hv).trans (le_numberFieldCoverLogModeRadii v Y.val p _ hCoeff n)
  have hArith := rationalFourierSourceArithmetic_of_logModeRadiusBudget A hRank classOf a hDistinct
    hNoninteger p (hZero.symm ▸ Y.isUnit) hSource e bad R hPos hModes
  have hRealize := rationalFourierPrefactor_realization_of_sourceArithmetic
    A (fun j => (a (classOf j) : K)) p hSource Y.val hZero.symm N hOne e.toRingHom
  exact ⟨fun h => hRealize.1 (hArith.1 h), fun h => hRealize.2 (hArith.2 h)⟩

end EValuesFactorization
