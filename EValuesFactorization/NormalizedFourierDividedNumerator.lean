import EValuesFactorization.NormalizedFourierEulerPrefixes
import EValuesFactorization.PowerSeriesPrefixMultiplication
import PolynomialConnectionClearing

/-! Prefix arithmetic of the exact polynomial divided numerators against the normalized Fourier frame. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

local notation "ι" => Fin r
local notation "PS" => K⟦X⟧

/-- In the normalized Euler coordinate the original ordinary polynomial
divided numerator is the falling Euler connection cleared by the same
polynomial power. The extra coordinate factor is exactly the pole removal. -/
theorem map_dividedPolynomialConnectionSequence_eq_euler
    (T : K[X]) (U : Matrix ι ι K[X]) (G : Matrix ι ι PS)
    (hG : (T : PS) • G = Polynomial.coeToPowerSeries.ringHom.mapMatrix U) (n : ℕ) :
    Polynomial.coeToPowerSeries.ringHom.mapMatrix (dividedPolynomialConnectionSequence (T * X) U n) =
      (T : PS) ^ n • powerSeriesEulerDividedConnection G n := by
  let e := ofPowerSeries ℤ K
  let φ := e.comp Polynomial.coeToPowerSeries.ringHom
  have hDeriv (p : K[X]) : stage14_laurentAlgebraDerivation (φ p) = φ p.derivative := by
    change laurentOrdinaryDerivation (e (p : PS)) = e (p.derivative : PS)
    rw [laurentOrdinaryDerivation_ofPowerSeries, PowerSeries.derivative_coe]
  have hX : φ (X : K[X]) = laurentIntegerMonomial (1 : ℤ) := by
    change e ((X : K[X]) : PS) = _
    rw [Polynomial.coe_X, ofPowerSeries_X]
    rfl
  have hMonPow (m : ℕ) : (laurentIntegerMonomial (1 : ℤ) : K⸨X⸩) ^ m =
      laurentIntegerMonomial (m : ℤ) := by
    induction m with
    | zero => simp [laurentIntegerMonomial_zero]
    | succ m ih => rw [pow_succ, ih, laurentIntegerMonomial_mul, Nat.cast_succ]
  have hClear (i j : ι) : φ (U i j) = φ (T * X) * powerSeriesEulerOrdinaryMatrix G i j := by
    have h := congrArg (fun Z : Matrix ι ι PS => e (Z i j)) hG
    change e ((T : PS) * G i j) = φ (U i j) at h
    rw [← h, map_mul, map_mul, hX]
    change φ T * e (G i j) = (φ T * laurentIntegerMonomial 1) * (laurentIntegerMonomial (-1) * e (G i j))
    calc
      _ = φ T * ((laurentIntegerMonomial 1 * laurentIntegerMonomial (-1)) * e (G i j)) := by
        rw [laurentIntegerMonomial_mul, add_neg_cancel, laurentIntegerMonomial_zero, one_mul]
      _ = _ := by ring
  apply Matrix.ext
  intro i j
  apply ofPowerSeries_injective (Γ := ℤ)
  change φ (dividedPolynomialConnectionSequence (T * X) U n i j) =
    e ((T : PS) ^ n * powerSeriesEulerDividedConnection G n i j)
  rw [dividedPolynomialConnectionSequence_map stage14_laurentAlgebraDerivation φ hDeriv
    (T * X) U (powerSeriesEulerOrdinaryMatrix G) hClear n i j, map_mul e, map_pow e,
    powerSeriesEulerDividedConnection_laurent, map_mul φ, hX, mul_pow, hMonPow]
  change _ = (φ T) ^ n * _
  ring

/-- The products of the exact ordinary divided numerators and the normalized
Fourier frame inherit the latter's common prefix denominators. -/
theorem exists_dividedPolynomialConnectionSequence_mul_frame_prefix_multiplier
    (T : K[X]) (U : Matrix ι ι K[X]) (G Z : Matrix ι ι PS) (M : Matrix ι ι K)
    (hNil : IsNilpotent M)
    (hG : (T : PS) • G = Polynomial.coeToPowerSeries.ringHom.mapMatrix U)
    (hZ : Z.map powerSeriesEuler = G * Z - Z * (PowerSeries.C K).mapMatrix M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ c : ℕ, (∀ m ≤ N, ∀ i j, IsIntegral ℤ ((c : K) * PowerSeries.coeff K m (Z i j))) →
      ∀ m ≤ N, ∀ n ≤ N, ∀ i j, IsIntegral ℤ ((D : K) * (c : K) *
        PowerSeries.coeff K m ((Polynomial.coeToPowerSeries.ringHom.mapMatrix
          (dividedPolynomialConnectionSequence (T * X) U n) * Z) i j)) := by
  classical
  obtain ⟨B, hB, hPrefix⟩ := exists_eulerDividedConnection_mul_frame_prefix_multiplier G Z M hNil hZ
  obtain ⟨C, hC, hCoeff⟩ := exists_positive_integral_multiplier_finset (T.support.image T.coeff)
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hT (k : ℕ) : IsIntegral ℤ ((C : K) * PowerSeries.coeff K k (T : PS)) := by
    rw [Polynomial.coeff_coe]
    by_cases hk : k ∈ T.support
    · exact hCoeff _ (Finset.mem_image_of_mem _ hk)
    · rw [Polynomial.not_mem_support_iff.mp hk, mul_zero]
      exact isIntegral_zero
  have hPow (n k : ℕ) : IsIntegral ℤ ((C : K) ^ n * PowerSeries.coeff K k ((T : PS) ^ n)) := by
    induction n generalizing k with
    | zero => simpa only [pow_zero, one_mul] using
        (by classical
            rw [PowerSeries.coeff_one]
            split_ifs
            · exact isIntegral_one
            · exact isIntegral_zero : IsIntegral ℤ (PowerSeries.coeff K k (1 : PS)))
    | succ n ih =>
      rw [pow_succ (C : K), pow_succ (T : PS)]
      exact isIntegral_coeff_powerSeries_mul_of_prefix ((T : PS) ^ n) T ((C : K) ^ n) C k
        (fun l _ => ih l) (fun l _ => hT l) k le_rfl
  refine ⟨(C : ℝ) * B, one_le_mul_of_one_le_of_one_le hC₁ hB, fun N => ?_⟩
  obtain ⟨D, hD, hSize, hInt⟩ := hPrefix N
  refine ⟨C ^ N * D, Nat.mul_pos (pow_pos hC _) hD, ?_, fun c hc m hm n hn i j => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hC₁ N.le_succ) hSize (by positivity) (by positivity)
  · rw [map_dividedPolynomialConnectionSequence_eq_euler T U G hG n, smul_mul_assoc,
      Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc ((C : K) ^ N) (D : K) (c : K)]
    apply isIntegral_coeff_powerSeries_mul_of_prefix _ _ _ _ N (fun k _ => ?_)
      (fun k hk => hInt c hc k hk n hn i j) m hm
    have hP : (C : K) ^ (N - n) * (C : K) ^ n = (C : K) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [← hP, mul_assoc]
    exact ((ordinaryJet_natCast_integral (K := K) C).pow _).mul (hPow n k)

end EValuesFactorization
