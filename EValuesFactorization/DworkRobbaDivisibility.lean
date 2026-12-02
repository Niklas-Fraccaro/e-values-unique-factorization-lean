import EValuesFactorization.DworkRobbaInitialCoefficients
import EValuesFactorization.GenericRationalGauge

/-! At a good place it suffices to bound the solution coefficients whose
positive indices are divisible by the residue characteristic. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

private theorem norm_sum_le_of_entry_norm_le {L ι : Type*} [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (f : ι → L) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, norm_zero] using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- In the coefficient recursion of an integral Taylor connection, an
index prime to the residue characteristic introduces no denominator cost. -/
theorem norm_formalMatrixCoeff_le_of_dvd_index {L ι : Type*}
    [NormedField L] [IsUltrametricDist L] [Fintype ι] [DecidableEq ι]
    (p : ℕ) (hNat : ∀ m : ℕ, ¬p ∣ m → ‖(m : L)‖ = 1)
    (Y A : Matrix ι ι L⟦X⟧) (hY : formalMatrixDerivative Y = A * Y)
    (h0 : (PowerSeries.constantCoeff L).mapMatrix Y = 1)
    (hA : ∀ m i j, ‖PowerSeries.coeff L m (A i j)‖ ≤ 1)
    (B : ℕ → ℝ) (hMono : Monotone B) (hB0 : 1 ≤ B 0)
    (hDvd : ∀ m : ℕ, 0 < m → p ∣ m → ∀ i j, ‖PowerSeries.coeff L m (Y i j)‖ ≤ B m) :
    ∀ m i j, ‖PowerSeries.coeff L m (Y i j)‖ ≤ B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j
    rcases m with _ | k
    · have hEntry := congrArg (fun Q : Matrix ι ι L => Q i j) h0
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.constantCoeff L (Y i j) = (1 : Matrix ι ι L) i j at hEntry
      rw [hEntry, Matrix.one_apply]
      split_ifs
      · simpa only [norm_one] using hB0
      · simpa only [norm_zero] using zero_le_one.trans hB0
    · by_cases hDiv : p ∣ k + 1
      · exact hDvd (k + 1) (Nat.succ_pos k) hDiv i j
      have hEq := congrArg (fun Q : Matrix ι ι L⟦X⟧ => PowerSeries.coeff L k (Q i j)) hY
      simp only [formalMatrixDerivative, Matrix.map_apply, PowerSeries.coeff_derivative,
        Matrix.mul_apply, map_sum, PowerSeries.coeff_mul] at hEq
      have hB : 0 ≤ B (k + 1) := zero_le_one.trans (hB0.trans (hMono (Nat.zero_le _)))
      calc
        ‖PowerSeries.coeff L (k + 1) (Y i j)‖ =
            ‖PowerSeries.coeff L (k + 1) (Y i j) * ((k : L) + 1)‖ := by
          rw [norm_mul, ← Nat.cast_succ, hNat _ hDiv, mul_one]
        _ ≤ _ := by
          rw [hEq]
          apply norm_sum_le_of_entry_norm_le _ _ hB
          intro a _
          apply norm_sum_le_of_entry_norm_le _ _ hB
          intro b hb
          have hIdx := Finset.mem_antidiagonal.mp hb
          have hlt : b.2 < k + 1 := by omega
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hA b.1 i a)).trans
            ((ih b.2 hlt a j).trans (hMono hlt.le))

section Quotient

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [Algebra K L]

omit [IsUltrametricDist L] in
private theorem norm_coeff_polynomialTaylorAt_le_one {t : L} (ht : IsGaussPoint (K := K) 1 t)
    (P : K[X]) (hP : gaussNNNorm 1 P ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff L n (polynomialTaylorAt t P)‖₊ ≤ 1 := by
  have h := coeff_polynomialTaylorAt_weight_le ht P n
  rw [one_pow, mul_one, constantCoeff_polynomialTaylorAt, ht] at h
  exact h.trans hP

/-- At the unit Gauss point, a quotient by a Gauss unit with integral
numerator has integral Taylor coefficients at every order. -/
theorem norm_coeff_rationalTaylorAt_div_le_one {t : L} (ht : IsGaussPoint (K := K) 1 t)
    (T U : K[X]) (hT : gaussNNNorm 1 T = 1) (hU : gaussNNNorm 1 U ≤ 1)
    (n : ℕ) :
    ‖PowerSeries.coeff L n (rationalTaylorAt zero_lt_one ht
      ((algebraMap K[X] (RatFunc K)) U / (algebraMap K[X] (RatFunc K)) T))‖ ≤ 1 := by
  let τ := rationalTaylorAt zero_lt_one ht
  let M := algebraMap K[X] (RatFunc K)
  let f := polynomialTaylorAt t T
  let g := polynomialTaylorAt t U
  have hConst : ‖PowerSeries.constantCoeff L f‖₊ = 1 := by
    change ‖PowerSeries.constantCoeff L (polynomialTaylorAt t T)‖₊ = _
    rw [constantCoeff_polynomialTaylorAt, ht, hT]
  have h0 : PowerSeries.constantCoeff L f ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at hConst
    exact zero_ne_one hConst
  have hTnz : M T ≠ 0 := by
    intro h
    have hZ := (RatFunc.algebraMap_injective K) (h.trans (map_zero M).symm)
    rw [hZ, gaussNNNorm_zero] at hT
    exact zero_ne_one hT
  have hClear : f * τ (M U / M T) = g := by
    change polynomialTaylorAt t T * τ (M U / M T) = polynomialTaylorAt t U
    rw [← rationalTaylorAt_algebraMap zero_lt_one ht T, ← rationalTaylorAt_algebraMap zero_lt_one ht U]
    change τ (M T) * τ (M U / M T) = τ (M U)
    rw [← map_mul, mul_comm (M T), div_mul_cancel₀ _ hTnz]
  have hDiv : τ (M U / M T) = f⁻¹ * g := by
    rw [← hClear, ← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]
  have hInv (m : ℕ) : ‖PowerSeries.coeff L m f⁻¹‖₊ ≤ 1 := by
    have h := powerSeries_inv_weightedCoeff_le_of_dominantConstant f 1 h0
      (fun j => by
        simpa only [one_pow, mul_one, hConst] using (norm_coeff_polynomialTaylorAt_le_one ht T hT.le j)) m
    simpa only [one_pow, mul_one, hConst, inv_one] using h
  change ‖PowerSeries.coeff L n (τ (M U / M T))‖ ≤ 1
  rw [hDiv, PowerSeries.coeff_mul]
  apply norm_sum_le_of_entry_norm_le _ _ zero_le_one
  intro a _
  rw [norm_mul]
  have h₁ : ‖PowerSeries.coeff L a.1 f⁻¹‖ ≤ 1 := NNReal.coe_le_coe.mpr (hInv a.1)
  have h₂ : ‖PowerSeries.coeff L a.2 g‖ ≤ 1 :=
    NNReal.coe_le_coe.mpr (norm_coeff_polynomialTaylorAt_le_one ht U hU a.2)
  simpa only [one_mul] using mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one

end Quotient

section Generic

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r : ℕ}

/-- In the actual normalized generic matrix at a good place, the full
estimate follows from the estimate at the positive prime multiples. -/
theorem norm_gaussPointFundamentalCoeff_le_dworkRobba_of_dvd_index
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin r) (Fin r) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    (hDvd : ∀ n : ℕ, 0 < n → p ∣ n → ∀ i j : Fin r,
      ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
        (p : ℝ) ^ ((r - 1) * Nat.log p n) / (gaussPointMatrixCappedRadius T U 0).toReal ^ n) :
    ∀ n (i j : Fin r),
      ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
        (p : ℝ) ^ ((r - 1) * Nat.log p n) / (gaussPointMatrixCappedRadius T U 0).toReal ^ n := by
  have hp : p.Prime := Fact.out
  let hρ : (0 : ℝ≥0) < 1 := zero_lt_one
  let L := CompletedGaussField K hρ
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let τ := rationalTaylorAt hρ (CompletedGaussField.isGaussPoint (K := K) hρ)
  let Y := gaussPointFundamentalMatrix hρ T U
  let M := algebraMap K[X] (RatFunc K)
  let A (i j : Fin r) := M (U i j) / M T
  have hTnz : M T ≠ 0 := by
    simpa only [M, map_zero] using (RatFunc.algebraMap_injective K).ne hT
  have hClear (i j : Fin r) : M (U i j) = M T * A i j := by
    change _ = _ * (_ / _)
    rw [mul_comm, div_mul_cancel₀ _ hTnz]
  have hEq : formalMatrixDerivative Y = τ.mapMatrix A * Y :=
    gaussPointFundamentalMatrix_derivative_eq_rationalTaylor hρ A T hT U hClear
  have hZero : (PowerSeries.constantCoeff L).mapMatrix Y = 1 := formalFundamentalMatrix_constantCoeff _
  have hA (n : ℕ) (i j : Fin r) : ‖PowerSeries.coeff L n ((τ.mapMatrix A) i j)‖ ≤ 1 :=
    norm_coeff_rationalTaylorAt_div_le_one (CompletedGaussField.isGaussPoint hρ) T (U i j)
      hTnorm (hU i j) n
  have hUnit (m : ℕ) (hm : ¬p ∣ m) : ‖(m : L)‖ = 1 := by
    have hOrd : ‖(m : K)‖ = 1 := by
      have hPos : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
      have hVal := padicValNat.eq_zero_of_not_dvd hm
      have hNorm := Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hPos : (m : ℚ_[p]) ≠ 0)
      rw [Padic.valuation_natCast, hVal] at hNorm
      rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
      simpa only [Nat.cast_zero, neg_zero, zpow_zero] using hNorm
    have hEmbed : ‖(m : L)‖₊ = ‖(m : K)‖₊ := by
      have h : ‖(Polynomial.C (m : K)).eval₂ (algebraMap K L) (CompletedGaussField.point hρ)‖₊ =
          gaussNNNorm 1 (Polynomial.C (m : K)) :=
        CompletedGaussField.isGaussPoint hρ (Polynomial.C (m : K))
      rwa [Polynomial.eval₂_C, map_natCast, gaussNNNorm_C] at h
    exact (congrArg NNReal.toReal hEmbed).trans hOrd
  let R := (gaussPointMatrixCappedRadius T U 0).toReal
  have hR : 0 < R := gaussPointMatrixCappedRadius_toReal_pos_padic p T hT U 0
  have hCap : gaussPointMatrixCappedRadius T U 0 ≤ 1 := by
    unfold gaussPointMatrixCappedRadius
    exact (min_le_left _ _).trans_eq (by simp)
  have hRle : R ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hCap
  let B (n : ℕ) := (p : ℝ) ^ ((r - 1) * Nat.log p n) / R ^ n
  have hBase : 1 ≤ B 0 := by simp [B]
  have hpReal : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hMono : Monotone B := by
    intro a b hab
    apply (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hpReal (Nat.mul_le_mul_left _ (Nat.log_mono_right hab)))
        (pow_nonneg hR.le _)).trans
    exact div_le_div_of_nonneg_left (pow_nonneg (zero_le_one.trans hpReal) _)
      (pow_pos hR _) (pow_le_pow_of_le_one hR.le hRle hab)
  exact norm_formalMatrixCoeff_le_of_dvd_index p hUnit Y (τ.mapMatrix A) hEq hZero hA B hMono hBase hDvd

end Generic

section NumberField

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- At good number-field places only the positive prime multiples in the
region above the factorial radius require the analytic estimate. -/
theorem numberFieldDworkRobbaCoefficientBound_of_dvd_and_factorialRadius_lt
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) (v : NumberField.FinitePlace K)
    (hTnorm : gaussNNNorm 1 (finitePlacePolynomial v T) = 1)
    (hU : ∀ i j, gaussNNNorm 1 (finitePlacePolynomialMatrix v U i j) ≤ 1)
    (hLarge : (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ) <
      numberFieldConnectionGenericRadius T U v → ∀ m : ℕ, 0 < m →
      finitePlaceRationalPrime v ∣ m → ∀ i j : Fin r,
      ‖PowerSeries.coeff _ m (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1)
        (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) i j)‖ ≤
        (finitePlaceRationalPrime v : ℝ) ^ ((r - 1) * Nat.log (finitePlaceRationalPrime v) m) /
          numberFieldConnectionGenericRadius T U v ^ m) :
    numberFieldDworkRobbaCoefficientBound T U v := by
  apply norm_gaussPointFundamentalCoeff_le_dworkRobba_of_dvd_index (finitePlaceRationalPrime v)
    (finitePlacePolynomial v T) (Polynomial.map_ne_zero hT) hTnorm
    (finitePlacePolynomialMatrix v U) hU
  intro n hn hd i j
  rcases le_or_gt (numberFieldConnectionGenericRadius T U v)
      (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ) with hR | hR
  · exact norm_gaussPointFundamentalCoeff_le_dworkRobba_of_radius_le_factorial
      (finitePlaceRationalPrime v) (finitePlacePolynomial v T) (Polynomial.map_ne_zero hT) hTnorm
      (finitePlacePolynomialMatrix v U) hU hR n i j
  · exact hLarge hR n hn hd i j

end NumberField

end EValuesFactorization
