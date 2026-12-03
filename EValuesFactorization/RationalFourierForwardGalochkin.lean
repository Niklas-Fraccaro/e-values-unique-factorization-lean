import EValuesFactorization.ConnectionNumeratorDegree
import EValuesFactorization.FourierSourceArithmeticPrefixes
import EValuesFactorization.NumberFieldPolynomialPrefixClearing
import EValuesFactorization.RationalFourierForwardNumeratorPrefixes
import WideEIntegralClosed.BroadLaurentConnection

/-! Strict and broad source arithmetic give Galochkin prefixes in the same normalized Fourier frame. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin d
local notation "F" => RatFunc K
local notation "L" => K⸨X⸩
local notation "P" => L[X]
local notation "PS" => K⟦X⟧

/-- In the same normalized ramified Fourier frame, strict and broad
factorial-normalized source arithmetic yield the corresponding common
Galochkin denominators of the actual divided ordinary connection. -/
theorem rationalFourier_normalizedFrame_galochkin_prefixes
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
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1)
    (T : K[X]) (hT : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X])
    (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hZ : (T : PS) • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z)
    (e : K →ₐ[ℚ] AlgebraicComplex) :
    let s (i j : ι) := logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
    let coeff (i j : ι) (k n : ℕ) := e ((n.factorial : K) * ((s i j).coeff n).coeff k)
    let G (N D : ℕ) := ∀ n ≤ N, ∀ i j k, IsIntegral ℤ
      ((D : K) * (dividedPolynomialConnectionSequence (T * X) U n i j).coeff k)
    ((∀ i j k, HasStrictEArithmetic (coeff i j k)) →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ G N D) ∧
    ((∀ i j k, WideE.HasWideEArithmetic (coeff i j k)) → HasSubfactorialPrefixDenominators G) := by
  let s (i j : ι) := logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
  let S (N c : ℕ) := ∀ n ≤ N, ∀ (i j : ι) (k : ℕ),
    IsIntegral ℤ ((c : K) * ((n.factorial : K) * ((s i j).coeff n).coeff k))
  let Q (n : ℕ) := dividedPolynomialConnectionSequence (T * X) U n
  let G (N D : ℕ) := ∀ n ≤ N, ∀ i j k, IsIntegral ℤ ((D : K) * (Q n i j).coeff k)
  obtain ⟨BV, b, hBV, hNPrefix⟩ :=
    exists_rationalFourier_normalizedFrame_numerator_forward_prefix_multiplier
      A basis w hw q hq m a ha p V hEntry H Z hFactor T hT U M hNil hZ
  let δ := max (T * X).natDegree
    ((Finset.univ : Finset (ι × ι)).sup fun ij => (U ij.1 ij.2).natDegree)
  have hTdeg : (T * X).natDegree ≤ δ := le_max_left _ _
  have hUdeg (i j : ι) : (U i j).natDegree ≤ δ :=
    (Finset.le_sup (f := fun ij : ι × ι => (U ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  let A₀ := 2 * δ + 1
  let A₁ := A₀ + b
  let cutoff (N : ℕ) := A₀ * (N + 1)
  have hA₀ : 0 < A₀ := Nat.succ_pos _
  have hA₁ : 0 < A₁ := hA₀.trans_le (Nat.le_add_right _ _)
  have hN (N : ℕ) : N ≤ cutoff N :=
    N.le_succ.trans (Nat.le_mul_of_pos_left _ hA₀)
  have hDegreeCutoff (N : ℕ) : 2 * (δ * N) ≤ cutoff N := by
    dsimp only [cutoff, A₀]
    rw [Nat.add_mul, one_mul, Nat.mul_succ, ← Nat.mul_assoc]
    omega
  have hCut (N : ℕ) : cutoff N + b ≤ A₁ * (N + 1) := by
    rw [show A₁ = A₀ + b by rfl, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b (Nat.succ_pos N)) _
  let mixed (N D : ℕ) := (∀ k ≤ cutoff N, ∀ i j, IsIntegral ℤ
    ((D : K) * PowerSeries.coeff K k (Z i j))) ∧
      (∀ k ≤ cutoff N, ∀ n ≤ N, ∀ i j, IsIntegral ℤ ((D : K) *
        PowerSeries.coeff K k ((Polynomial.coeToPowerSeries.ringHom.mapMatrix (Q n) * Z) i j)))
  let extra (N D : ℕ) := ∀ c : ℕ, S (A₁ * (N + 1)) c → mixed N (c * D)
  let BQ := BV ^ (A₀ + 1)
  have hBQ : 1 ≤ BQ := one_le_pow₀ hBV
  have hExtra (N : ℕ) : ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ BQ ^ (N + 1) ∧ extra N D := by
    obtain ⟨D, hD, hSize, hInt⟩ := hNPrefix (cutoff N)
    refine ⟨D, hD, ?_, fun c hc => ?_⟩
    · have hIndex : cutoff N + 1 ≤ (A₀ + 1) * (N + 1) := by
        calc
          _ ≤ A₀ * (N + 1) + (N + 1) :=
            Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le N)) _
          _ = _ := by rw [Nat.add_mul A₀ 1, one_mul]
      exact hSize.trans ((pow_le_pow_right₀ hBV hIndex).trans_eq (pow_mul _ _ _))
    · obtain ⟨hZ', hQ'⟩ := hInt c (fun n hn => hc n (hn.trans (hCut N)))
      refine ⟨fun k hk i j => ?_, fun k hk n hn i j => ?_⟩
      · simpa only [Nat.cast_mul, mul_comm (c : K) (D : K)] using hZ' k hk i j
      · simpa only [Nat.cast_mul, mul_comm (c : K) (D : K)] using hQ' k hk n (hn.trans (hN N)) i j
  have hClear (N D : ℕ) (hD : 0 < D) (hmix : mixed N D) : G N (D ^ (2 * d)) := by
    intro n hn
    let W := Polynomial.coeToPowerSeries.ringHom.mapMatrix (Q n) * Z
    exact isIntegral_polynomialMatrixCoeff_of_mul_prefix hD (Q n)
      (fun i j => (natDegree_dividedPolynomialConnectionSequence_le (T * X) U δ hTdeg hUdeg n i j).trans
        (Nat.mul_le_mul_left δ hn)) Z W rfl hZ₀
      (fun k hk => hmix.1 k (hk.trans (hDegreeCutoff N)))
      (fun k hk => hmix.2 k (hk.trans (hDegreeCutoff N)) n hn)
  obtain ⟨hStrict, hWide⟩ := rationalFourierSourceRows_prefix_denominators p w e
  constructor
  · intro h
    obtain ⟨B, hB, hSrc⟩ := hStrict h
    let C := B ^ (A₁ + 1) * BQ
    have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hBQ
    refine ⟨C ^ (2 * d), one_le_pow₀ hC, fun N => ?_⟩
    obtain ⟨c, hc, hcs, hSrc'⟩ := hSrc (A₁ * (N + 1))
    obtain ⟨D, hD, hDs, he⟩ := hExtra N
    have hIndex : A₁ * (N + 1) + 1 ≤ (A₁ + 1) * (N + 1) := by
      calc
        _ ≤ A₁ * (N + 1) + (N + 1) :=
          Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le N)) _
        _ = _ := by rw [Nat.add_mul (A₁ : ℕ) 1, one_mul]
    have hMixSize : ((c * D : ℕ) : ℝ) ≤ C ^ (N + 1) := by
      change ((c * D : ℕ) : ℝ) ≤ (B ^ (A₁ + 1) * BQ) ^ (N + 1)
      rw [Nat.cast_mul, mul_pow, ← pow_mul]
      exact mul_le_mul (hcs.trans (pow_le_pow_right₀ hB hIndex)) hDs (by positivity) (by positivity)
    refine ⟨(c * D) ^ (2 * d), pow_pos (Nat.mul_pos hc hD) _, ?_,
      hClear N _ (Nat.mul_pos hc hD) (he c hSrc')⟩
    rw [Nat.cast_pow, pow_right_comm C]
    exact pow_le_pow_left₀ (by positivity) hMixSize _
  · intro h
    have hMix : HasSubfactorialPrefixDenominators mixed :=
      (hWide h).affine_mul hA₁ BQ hBQ hExtra (fun _ c _ hc he => he c hc)
    intro ε hε
    let k := 2 * d
    let η := ε / ((k : ℝ) + 1)
    have hη : 0 < η := by dsimp only [η]; positivity
    have hk : η * (k : ℝ) ≤ ε := by
      calc
        _ ≤ η * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
        _ = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨B, hB, hMix'⟩ := hMix η hη
    refine ⟨B ^ k, one_le_pow₀ hB, fun N => ?_⟩
    obtain ⟨D, hD, hSize, hClears⟩ := hMix' N
    refine ⟨D ^ k, pow_pos hD _, ?_, hClear N D hD hClears⟩
    have hFac : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
    calc
      _ = (D : ℝ) ^ k := Nat.cast_pow _ _
      _ ≤ (B * (N.factorial : ℝ) ^ η) ^ k := pow_le_pow_left₀ (by positivity) hSize _
      _ = B ^ k * (N.factorial : ℝ) ^ (η * (k : ℝ)) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hFac hk) (by positivity)

end EValuesFactorization
