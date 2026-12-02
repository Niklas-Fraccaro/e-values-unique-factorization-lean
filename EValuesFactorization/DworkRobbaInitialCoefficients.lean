import EValuesFactorization.NumberFieldBombieriGalochkin

/-! Elementary local Dwork--Robba estimates at good finite places. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

section Generic

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r : ℕ}

/-- The cleared recurrence gives the factorial bound at every order when
the clearing is a Gauss unit and the numerators have norm at most one. -/
theorem nnnorm_gaussPointFundamentalCoeff_le_factorial_inv
    (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin r) (Fin r) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    (n : ℕ) (i j : Fin r) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖₊ ≤
      ‖(n.factorial : K)‖₊⁻¹ := by
  have hSeq := gaussNNNorm_polynomialConnectionSequence_le
    (zero_lt_one : (0 : ℝ≥0) < 1) T U 1 (by simp [hTnorm]) hU n i j
  rw [one_pow] at hSeq
  have hNorm := gaussNNNorm_dividedPolynomialConnectionSequence T hT U n i j
  rw [hTnorm, one_pow, mul_one] at hNorm
  rw [← hNorm, dividedPolynomialConnectionSequence, gaussNNNorm_mul zero_lt_one, gaussNNNorm_C,
    nnnorm_inv]
  exact mul_le_of_le_one_right (zero_le _) hSeq

omit [IsUltrametricDist K] [CharZero K] in
/-- Legendre's formula bounds the norm of every factorial below by the
corresponding power of the p-adic factorial radius. -/
theorem padicFactorialRadius_pow_le_norm_factorial (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (n : ℕ) : (padicFactorialRadius p : ℝ) ^ n ≤ ‖(n.factorial : K)‖ := by
  have hp : p.Prime := Fact.out
  have hpReal : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hLeg := sub_one_mul_padicValNat_factorial (p := p) n
  have hNat : (p - 1) * padicValNat p n.factorial ≤ n := hLeg.trans_le (Nat.sub_le _ _)
  have hReal : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
    have hCast : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hNat
    simpa only [Nat.cast_sub hp.one_le, Nat.cast_one] using hCast
  have hE : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
    (le_div_iff₀ (sub_pos.mpr hpReal)).mpr (by simpa only [mul_comm] using hReal)
  have hCast : ‖(n.factorial : K)‖ = ‖(n.factorial : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  have hPadic : ‖(n.factorial : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      Padic.valuation_natCast]
  rw [hCast, hPadic, padicFactorialRadius, NNReal.coe_rpow, NNReal.coe_natCast,
    ← Real.rpow_mul_natCast (zero_le_one.trans hpReal.le), ← Real.rpow_intCast]
  apply Real.rpow_le_rpow_of_exponent_le hpReal.le
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [neg_mul, one_div, inv_mul_eq_div]
  exact neg_le_neg hE

/-- For a good place the actual normalized Taylor coefficients below the
residue characteristic are integral in the Gauss norm. -/
theorem norm_gaussPointFundamentalCoeff_le_one_of_lt_prime (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin r) (Fin r) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    {n : ℕ} (hn : n < p) (i j : Fin r) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤ 1 := by
  have hZero := dividedConnectionPrefixLogCost_eq_zero_of_lt_prime p T U hn hTnorm.le hU
  have hBound : dividedConnectionPrefixLogCost T U n ≤ ((1 : ℕ).factorization p : ℝ) *
      Real.log (p : ℝ) := by simp [hZero]
  have hPoly : gaussNNNorm 1 (dividedPolynomialConnectionSequence T U n i j) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    have h := norm_mul_dividedConnectionCoeff_le_one p T U (d := 1) zero_lt_one
      (Nat.le_refl n) i j k hBound
    rw [one_pow, mul_one]
    apply NNReal.coe_le_coe.mp
    simpa only [Nat.cast_one, one_mul, NNReal.coe_one, coe_nnnorm] using h
  rw [gaussNNNorm_dividedPolynomialConnectionSequence T hT U n i j, hTnorm, one_pow, mul_one] at hPoly
  exact NNReal.coe_le_coe.mpr hPoly

/-- The local Dwork--Robba estimate for indices below the residue characteristic
follows from the initial integrality and the unit cap on the radius. -/
theorem norm_gaussPointFundamentalCoeff_le_dworkRobba_of_lt_prime
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin r) (Fin r) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    {n : ℕ} (hn : n < p) (i j : Fin r) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
      (p : ℝ) ^ ((r - 1) * Nat.log p n) / (gaussPointMatrixCappedRadius T U 0).toReal ^ n := by
  apply (norm_gaussPointFundamentalCoeff_le_one_of_lt_prime p T hT hTnorm U hU hn i j).trans
  have hCap : gaussPointMatrixCappedRadius T U 0 ≤ 1 := by
    unfold gaussPointMatrixCappedRadius
    exact (min_le_left _ _).trans_eq (by simp)
  have hR := gaussPointMatrixCappedRadius_toReal_pos_padic p T hT U 0
  have hRle : (gaussPointMatrixCappedRadius T U 0).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hCap
  rw [Nat.log_of_lt hn, mul_zero, pow_zero, le_div_iff₀ (pow_pos hR n), one_mul]
  exact pow_le_one₀ hR.le hRle

/-- At or below the factorial radius, the elementary factorial bound already
gives the full local coefficient estimate in every rank. -/
theorem norm_gaussPointFundamentalCoeff_le_dworkRobba_of_radius_le_factorial
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin r) (Fin r) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    (hRadius : (gaussPointMatrixCappedRadius T U 0).toReal ≤ (padicFactorialRadius p : ℝ))
    (n : ℕ) (i j : Fin r) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
      (p : ℝ) ^ ((r - 1) * Nat.log p n) / (gaussPointMatrixCappedRadius T U 0).toReal ^ n := by
  let R := (gaussPointMatrixCappedRadius T U 0).toReal
  have hR : 0 < R := gaussPointMatrixCappedRadius_toReal_pos_padic p T hT U 0
  have hF : R ^ n ≤ ‖(n.factorial : K)‖ :=
    (pow_le_pow_left₀ hR.le hRadius _).trans (padicFactorialRadius_pow_le_norm_factorial p (K := K) n)
  have hInv : ‖(n.factorial : K)‖⁻¹ ≤ 1 / R ^ n := by
    rw [one_div]
    exact (inv_le_inv₀ ((pow_pos hR n).trans_le hF) (pow_pos hR n)).mpr hF
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ ((r - 1) * Nat.log p n) :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h := NNReal.coe_le_coe.mpr (nnnorm_gaussPointFundamentalCoeff_le_factorial_inv T hT hTnorm U hU n i j)
  simp only [NNReal.coe_inv, coe_nnnorm] at h
  exact h.trans (hInv.trans (div_le_div_of_nonneg_right hP (pow_nonneg hR.le n)))

end Generic

section NumberField

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- In the actual number-field system the remaining estimate concerns
indices at least the residue characteristic and radii above the factorial radius. -/
theorem numberFieldDworkRobbaCoefficientBound_of_ge_prime_and_factorialRadius_lt
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) (v : NumberField.FinitePlace K)
    (hTnorm : gaussNNNorm 1 (finitePlacePolynomial v T) = 1)
    (hU : ∀ i j, gaussNNNorm 1 (finitePlacePolynomialMatrix v U i j) ≤ 1)
    (hLarge : (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ) <
      numberFieldConnectionGenericRadius T U v → ∀ m : ℕ,
      finitePlaceRationalPrime v ≤ m → ∀ i j : Fin r,
      ‖PowerSeries.coeff _ m (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1)
        (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) i j)‖ ≤
        (finitePlaceRationalPrime v : ℝ) ^ ((r - 1) * Nat.log (finitePlaceRationalPrime v) m) /
          numberFieldConnectionGenericRadius T U v ^ m) :
    numberFieldDworkRobbaCoefficientBound T U v := by
  intro n i j
  rcases lt_or_ge n (finitePlaceRationalPrime v) with hn | hn
  · exact norm_gaussPointFundamentalCoeff_le_dworkRobba_of_lt_prime (finitePlaceRationalPrime v)
      (finitePlacePolynomial v T) (Polynomial.map_ne_zero hT) hTnorm
      (finitePlacePolynomialMatrix v U) hU hn i j
  · rcases le_or_gt (numberFieldConnectionGenericRadius T U v)
      (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ) with hR | hR
    · exact norm_gaussPointFundamentalCoeff_le_dworkRobba_of_radius_le_factorial
        (finitePlaceRationalPrime v) (finitePlacePolynomial v T) (Polynomial.map_ne_zero hT) hTnorm
        (finitePlacePolynomialMatrix v U) hU hR n i j
    · exact hLarge hR n hn i j

end NumberField

end EValuesFactorization
