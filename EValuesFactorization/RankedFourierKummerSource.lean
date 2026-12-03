import EValuesFactorization.RationalFourierKummerRank

/-! The same Kummer twist supplies both the source equations and the Fourier rank. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι b : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype b]

local notation "P" => LaurentPolynomial K
local notation "S" => LaurentSeries K
local notation "C₀" => (HahnSeries.C : K →+* S)

/-- The Kummer shift chosen for the actual source frame also makes its
indicial matrices invertible and preserves the formal gauge at infinity. -/
theorem exists_ranked_kummerTwistedSourceFrame
    (A : Matrix ι ι P) (a : b → ℚ) (classOf : ι → b)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (p : Matrix ι ι S[X]) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (N Minf : Matrix ι ι K) (Rinf : Matrix ι ι S)
    (hN : IsNilpotent N) (hComm : Commute N (Matrix.diagonal fun j => (a (classOf j) : K)))
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * A.map (laurentPolynomialToSeries (k := K)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : K) •
        (C₀).mapMatrix (Matrix.diagonal (fun j => (a (classOf j) : K)) + N)) * H₀.val)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val)
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i) :
    ∃ c : ℚ,
      (∀ k (r : ℤ), a k + c ≠ (r : ℚ)) ∧
      (∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, (a i + c) - (a j + c) ≠ (r : ℚ)) ∧
      (FiniteDimensional (RatFunc K) (RationalFourierSpace (fourierKummerTwist (c : K) A)) ∧
        Module.finrank (RatFunc K) (RationalFourierSpace (fourierKummerTwist (c : K) A)) = Fintype.card ι) ∧
      ∀ j i, generalizedLogOrdinaryDerivative ((a (classOf j) + c : ℚ) : K)
          (logPolynomialToCoefficientSeries (p i j)) =
        ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ*
          (fourierKummerTwist (c : K) A).map logLaurentPolynomialEmbedding) i := by
  obtain ⟨c, hNoninteger, hY⟩ := exists_nonintegral_fourierKummerTwist A a classOf
    (fun j i => logPolynomialToCoefficientSeries (p i j)) hSource
  refine ⟨c, ?_, ?_, ?_, hY⟩
  · intro k r hr
    exact hNoninteger k r (by exact_mod_cast hr)
  · intro i j hij r
    rw [add_sub_add_right_eq_sub]
    exact hDistinct hij r
  · apply rationalFourier_finrank_of_kummerTwistedFormalGauges A H₀ Hinf _ Minf Rinf (c : K) _ hRinf hG₀ hGinf
    intro r
    apply isUnit_kummerShiftedResidue (fun j => (a (classOf j) : K)) N hN hComm (c : K) _ r
    intro j z
    simpa only [Rat.cast_add] using hNoninteger (classOf j) z

end EValuesFactorization
