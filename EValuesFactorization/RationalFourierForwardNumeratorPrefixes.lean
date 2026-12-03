import EValuesFactorization.NormalizedFourierDividedNumerator
import EValuesFactorization.NormalizedFourierForwardPrefixes
import EValuesFactorization.RationalFourierForwardPrefixes

/-! From original factorial-normalized coefficients to the actual Fourier divided numerators times their frame. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin d
local notation "F" => RatFunc K
local notation "L" => K⸨X⸩
local notation "P" => L[X]
local notation "PS" => K⟦X⟧

/-- In the actual normalized Fourier frame, a joint factorial-normalized
prefix of the chosen Laurent rows clears both the ordinary frame and its
products with the exact ordinary divided numerators. -/
theorem exists_rationalFourier_normalizedFrame_numerator_forward_prefix_multiplier
    (A : Matrix ι ι (LaurentPolynomial K)) (basis : Basis ι F (RationalFourierSpace A))
    (w : Matrix ι ι (LaurentPolynomial K))
    (hw : ∀ i, basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap (w i)))
    (q : ℕ) (hq : q ≠ 0) (m : ι → ℤ) (a : ι → ℚ) (ha : ∀ j (z : ℤ), (a j : K) ≠ (z : K))
    (p : Matrix ι ι P) (V : Matrix ι ι L)
    (hEntry : ∀ (i j : ι) (v : ι → LaurentPolynomial K) (f : P),
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v) →
      logPolynomialToCoefficientSeries f =
        fourierLogBlockEquiv (a j : K) (ha j)
          (logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) v) →
      V i j = single (m j) (1 : K) * stage38_laurentRamification q hq (f.coeff 0))
    (H : (Matrix ι ι (LaurentPolynomial K))ˣ) (Z : Matrix ι ι PS)
    (hFactor : V = laurentPolynomialToSeries.toRingHom.mapMatrix H.val * (ofPowerSeries ℤ K).mapMatrix Z)
    (T : K[X]) (hT : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X])
    (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hZ : (T : PS) • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z) :
    let s (i j : ι) := logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
    ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ c : ℕ, (∀ n ≤ N + r, ∀ (i j : ι) (k : ℕ),
        IsIntegral ℤ ((c : K) * ((n.factorial : K) * ((s i j).coeff n).coeff k))) →
      (∀ k ≤ N, ∀ i j, IsIntegral ℤ ((D : K) * (c : K) * PowerSeries.coeff K k (Z i j))) ∧
      (∀ k ≤ N, ∀ n ≤ N, ∀ i j, IsIntegral ℤ ((D : K) * (c : K) *
        PowerSeries.coeff K k ((Polynomial.coeToPowerSeries.ringHom.mapMatrix
          (dividedPolynomialConnectionSequence (T * X) U n) * Z) i j))) := by
  have hUnit : IsUnit (T : PS) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
    exact isUnit_iff_ne_zero.mpr hT
  obtain ⟨t, ht⟩ := hUnit
  let Uₚ := Polynomial.coeToPowerSeries.ringHom.mapMatrix U
  let G := t.inv • Uₚ
  have htInv : t.inv * t.val = 1 := t.inv_mul
  have htInv' : t.val * t.inv = 1 := t.mul_inv
  have hG : (T : PS) • G = Uₚ := by
    change (T : PS) • (t.inv • Uₚ) = Uₚ
    rw [← ht, smul_smul, htInv', one_smul]
  have hFrame : Z.map powerSeriesEuler = G * Z - Z * (PowerSeries.C K).mapMatrix M := by
    apply eq_sub_of_add_eq
    calc
      _ = t.inv • (t.val • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M)) := by
        rw [smul_smul, htInv, one_smul]
      _ = _ := by
        rw [ht, hZ]
        exact (smul_mul_assoc t.inv Uₚ Z).symm
  obtain ⟨BV, rV, hBV, hVPrefix⟩ := exists_rationalFourierLaurentBasis_forward_prefix_multiplier
    A basis w hw q hq m a ha p V hEntry
  obtain ⟨C, rH, hC, hZPrefix⟩ := exists_normalizedFourierFrame_forward_prefix_multiplier H V Z hFactor
  obtain ⟨BN, hBN, hNPrefix⟩ := exists_dividedPolynomialConnectionSequence_mul_frame_prefix_multiplier
    T U G Z M hNil hG hFrame
  let A₀ := (C : ℝ) * BV ^ rH
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hA₀ : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hBV)
  let BZ := A₀ * BV
  have hBZ : 1 ≤ BZ := one_le_mul_of_one_le_of_one_le hA₀ hBV
  refine ⟨BN * BZ, rH + rV, one_le_mul_of_one_le_of_one_le hBN hBZ, fun N => ?_⟩
  obtain ⟨DV, hDV, hDVSize, hVInt⟩ := hVPrefix (N + rH)
  obtain ⟨DN, hDN, hDNSize, hNInt⟩ := hNPrefix N
  have hSize : (C : ℝ) * (DV : ℝ) ≤ BZ ^ (N + 1) := by
    have h₁ : A₀ ≤ A₀ ^ (N + 1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hA₀ (Nat.succ_le_succ (Nat.zero_le N)))
    calc
      _ ≤ (C : ℝ) * BV ^ ((N + rH) + 1) := mul_le_mul_of_nonneg_left hDVSize (by positivity)
      _ = A₀ * BV ^ (N + 1) := by
        rw [show (N + rH) + 1 = rH + (N + 1) by omega, pow_add]
        exact (mul_assoc _ _ _).symm
      _ ≤ A₀ ^ (N + 1) * BV ^ (N + 1) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  refine ⟨DN * (C * DV), Nat.mul_pos hDN (Nat.mul_pos hC hDV), ?_, fun c hc => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul hDNSize hSize (by positivity) (by positivity)
  · have hVInt' (i j : ι) (l : ℤ) (hl : l ≤ ((N + rH : ℕ) : ℤ)) :
        IsIntegral ℤ ((↑(DV * c) : K) * (V i j).coeff l) := by
      rw [Nat.cast_mul]
      exact hVInt c (fun n hn i j k => hc n (by omega) i j k) i j l hl
    have hZInt := hZPrefix N (DV * c) hVInt'
    constructor
    · intro k hk i j
      convert (ordinaryJet_natCast_integral (K := K) DN).mul (hZInt k hk i j) using 1
      push_cast
      ring
    · intro k hk n hn i j
      have h := hNInt (C * (DV * c)) hZInt k hk n hn i j
      convert h using 1
      push_cast
      ring

end EValuesFactorization
