import EValuesFactorization.NormalizedRationalSeriesDenominators
import EValuesFactorization.RationalFourierRegularClearing

/-! Fixed rational basis coefficients have exponential denominator growth in Laurent expansion. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "PS" => PowerSeries K

/-- The Laurent expansion of a rational function is a fixed monomial shift
of a power series with a normalized polynomial denominator. -/
theorem exists_normalizedRationalSeries_of_rationalLaurentExpansion (f : F) :
    ∃ (r : ℕ) (P Q : K[X]) (a : PS),
      Q.coeff 0 = 1 ∧ (Q : PS) * a = P ∧
      ordinaryLaurentExpansion f = single (-(r : ℤ)) (1 : K) * ofPowerSeries ℤ K a := by
  let r := f.denom.natTrailingDegree
  have hDvd : (Polynomial.X : K[X]) ^ r ∣ f.denom :=
    Polynomial.X_pow_dvd_iff.mpr fun _ h => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨Q, hFactor⟩ := hDvd
  have hQ₀ : Q.coeff 0 ≠ 0 := by
    have h := congrArg (fun p : K[X] => p.coeff r) hFactor
    change f.denom.coeff r = (Polynomial.X ^ r * Q).coeff r at h
    rw [Polynomial.coeff_X_pow_mul', if_pos (le_refl r), tsub_self] at h
    exact h ▸ (Polynomial.coeff_natTrailingDegree_ne_zero.mpr f.denom_ne_zero)
  let P := f.num
  let a := (P : PS) * (Q : PS)⁻¹
  let e : PS →+* S := ofPowerSeries ℤ K
  let t : S := single (r : ℤ) 1
  let ti : S := single (-(r : ℤ)) 1
  have hQi : PowerSeries.constantCoeff K (Q : PS) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have ha : (Q : PS) * a = (P : PS) := by
    change (Q : PS) * ((P : PS) * (Q : PS)⁻¹) = _
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hQi, mul_one]
  have hPower : ordinaryLaurentExpansion (algebraMap K[X] F ((Polynomial.X : K[X]) ^ r)) = t := by
    rw [map_pow, RatFunc.algebraMap_X, ordinaryLaurentExpansion_X_pow]
  have hDenom : ordinaryLaurentExpansion (algebraMap K[X] F f.denom) = t * e (Q : PS) := by
    rw [hFactor, map_mul, map_mul, hPower, ordinaryLaurentExpansion_polynomial]
  have hDenomNe : ordinaryLaurentExpansion (algebraMap K[X] F f.denom) ≠ 0 :=
    (map_ne_zero ordinaryLaurentExpansion).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
      f.denom_ne_zero)
  have hF : ordinaryLaurentExpansion f * (t * e (Q : PS)) = e (P : PS) := by
    rw [← hDenom]
    conv_lhs => arg 1; rw [← f.num_div_denom]
    rw [map_div₀, div_mul_cancel₀ _ hDenomNe,
      ordinaryLaurentExpansion_polynomial]
  have hInverse : ti * t = 1 := by simp [ti, t, single_mul_single]
  have hExpand : ordinaryLaurentExpansion f = ti * e a := by
    apply mul_right_cancel₀ (show t * e (Q : PS) ≠ 0 from hDenom ▸ hDenomNe)
    rw [hF, mul_mul_mul_comm, hInverse, one_mul, ← map_mul, mul_comm a, ha]
  let c := (Q.coeff 0)⁻¹
  let P' := Polynomial.C c * P
  let Q' := Polynomial.C c * Q
  refine ⟨r, P', Q', a, ?_, ?_, hExpand⟩
  · rw [show Q' = Polynomial.C c * Q from rfl, Polynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hQ₀
  · change ((Polynomial.C c * Q : K[X]) : PS) * a = ((Polynomial.C c * P : K[X]) : PS)
    rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, ha]

/-- A fixed rational entry in a basis change has exponentially bounded
prefix denominators, even when its Laurent expansion starts at a pole. -/
theorem exists_denominator_of_rationalLaurentExpansion [NumberField K] (f : F) :
    ∃ (r D : ℕ), 0 < D ∧ (∀ k < -(r : ℤ), (ordinaryLaurentExpansion f).coeff k = 0) ∧
      ∀ n m : ℕ, m ≤ n →
        IsIntegral ℤ ((D : K) ^ (n + 1) * (ordinaryLaurentExpansion f).coeff ((m : ℤ) - r)) := by
  obtain ⟨r, P, Q, a, hQ, ha, hExp⟩ := exists_normalizedRationalSeries_of_rationalLaurentExpansion f
  obtain ⟨D, hD, hBound⟩ := exists_denominator_of_normalizedRationalSeries P Q hQ a ha
  refine ⟨r, D, hD, ?_, ?_⟩
  · intro k hk
    rw [hExp, show k = (k + (r : ℤ)) + (-(r : ℤ)) by omega, coeff_single_mul_add, one_mul]
    exact powerSeries_laurent_coeff_neg a _ (by omega)
  · intro n m hm
    rw [hExp, sub_eq_add_neg, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]
    exact hBound n m hm

end EValuesFactorization
