import EValuesFactorization.NumberFieldPrimeFibers
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! Normalize each actual finite-place absolute value to extend the usual
absolute value on the corresponding rational p-adic field. -/

noncomputable section

open NumberField

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

private theorem finitePlace_natCast_le_one (v : FinitePlace K) (n : ℕ) :
    v (n : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa only [map_natCast] using FinitePlace.norm_le_one v.maximalIdeal (n : 𝓞 K)

private theorem finitePlace_natCast_lt_one_iff (v : FinitePlace K) (n : ℕ) :
    v (n : K) < 1 ↔ finitePlaceRationalPrime v ∣ n := by
  rw [← FinitePlace.norm_embedding_eq,
    ← map_natCast (algebraMap (𝓞 K) K),
    FinitePlace.norm_lt_one_iff_mem, ← map_natCast (algebraMap ℤ (𝓞 K))]
  change ((n : ℤ) ∈ v.maximalIdeal.asIdeal.under ℤ) ↔ _
  rw [← span_finitePlaceRationalPrime v, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]

private theorem finitePlace_prime_pos (v : FinitePlace K) :
    0 < v (finitePlaceRationalPrime v : K) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (finitePlaceRationalPrime_prime v).ne_zero)

private theorem finitePlace_prime_lt_one (v : FinitePlace K) :
    v (finitePlaceRationalPrime v : K) < 1 :=
  (finitePlace_natCast_lt_one_iff v _).mpr dvd_rfl

/-- The positive exponent that gives the contracted rational prime absolute
value `p⁻¹`. -/
def finitePlaceNormExponent (v : FinitePlace K) : ℝ :=
  Real.log (finitePlaceRationalPrime v : ℝ) / (-Real.log (v (finitePlaceRationalPrime v : K)))

theorem finitePlaceNormExponent_pos (v : FinitePlace K) :
    0 < finitePlaceNormExponent v :=
  div_pos (Real.log_pos (by exact_mod_cast (finitePlaceRationalPrime_prime v).one_lt))
    (neg_pos.mpr (Real.log_neg (finitePlace_prime_pos v) (finitePlace_prime_lt_one v)))

private theorem finitePlace_add_le_max (v : FinitePlace K) (x y : K) :
    v (x + y) ≤ max (v x) (v y) := by
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq v x,
    ← FinitePlace.norm_embedding_eq v y, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

private theorem finitePlaceNorm_add_le_max (v : FinitePlace K) (x y : K) :
    v (x + y) ^ finitePlaceNormExponent v ≤
      max (v x ^ finitePlaceNormExponent v) (v y ^ finitePlaceNormExponent v) := by
  have h := Real.rpow_le_rpow (apply_nonneg v _) (finitePlace_add_le_max v x y)
    (finitePlaceNormExponent_pos v).le
  refine h.trans ?_
  rcases le_total (v x) (v y) with hxy | hyx
  · rw [max_eq_right hxy]
    exact le_max_right _ _
  · rw [max_eq_left hyx]
    exact le_max_left _ _

/-- The absolute value of a finite place in the normalization of `ℚ_p`. -/
def finitePlacePadicAbsoluteValue (v : FinitePlace K) : AbsoluteValue K ℝ where
  toFun x := v x ^ finitePlaceNormExponent v
  map_mul' x y := by
    rw [map_mul, Real.mul_rpow (apply_nonneg v _) (apply_nonneg v _)]
  nonneg' _ := Real.rpow_nonneg (apply_nonneg v _) _
  eq_zero' x := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (apply_nonneg v _), map_eq_zero]
    exact and_iff_left (finitePlaceNormExponent_pos v).ne'
  add_le' x y := (finitePlaceNorm_add_le_max v x y).trans
    (max_le (le_add_of_nonneg_right (Real.rpow_nonneg (apply_nonneg v _) _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (apply_nonneg v _) _)))

theorem finitePlacePadicAbsoluteValue_add_le_max (v : FinitePlace K) (x y : K) :
    finitePlacePadicAbsoluteValue v (x + y) ≤
      max (finitePlacePadicAbsoluteValue v x) (finitePlacePadicAbsoluteValue v y) :=
  finitePlaceNorm_add_le_max v x y

/-- Normalizing the finite-place absolute value preserves its closed unit ball. -/
theorem finitePlacePadicAbsoluteValue_le_one_iff (v : FinitePlace K) (x : K) :
    finitePlacePadicAbsoluteValue v x ≤ 1 ↔ v x ≤ 1 := by
  change v x ^ finitePlaceNormExponent v ≤ (1 : ℝ) ↔ v x ≤ 1
  simpa only [Real.one_rpow] using Real.rpow_le_rpow_iff
    (apply_nonneg v x) zero_le_one (finitePlaceNormExponent_pos v)

theorem finitePlacePadicAbsoluteValue_prime (v : FinitePlace K) :
    finitePlacePadicAbsoluteValue v (finitePlaceRationalPrime v : K) =
      (finitePlaceRationalPrime v : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < finitePlaceRationalPrime v := by
    exact_mod_cast (finitePlaceRationalPrime_prime v).pos
  have hv := finitePlace_prime_pos v
  have hLog := (Real.log_neg hv (finitePlace_prime_lt_one v)).ne
  change v (finitePlaceRationalPrime v : K) ^ finitePlaceNormExponent v = _
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hv _) (inv_pos.mpr hp)
  rw [Real.log_rpow hv, Real.log_inv, finitePlaceNormExponent]
  field_simp [hLog]

variable (v : FinitePlace K)

local notation "pᵥ" => finitePlaceRationalPrime v

/-- The normalized absolute value agrees with the rational p-adic norm
on all natural numbers. -/
theorem finitePlacePadicAbsoluteValue_natCast (n : ℕ) :
    finitePlacePadicAbsoluteValue v (n : K) = ‖(n : ℚ_[pᵥ])‖ := by
  by_cases hn : n = 0
  · simp [hn]
  let k := padicValNat pᵥ n
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := pᵥ) (n := n)
  change n = pᵥ ^ k * m at hm
  have hmUnit : ¬pᵥ ∣ m := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := pᵥ) hn
    change pᵥ ^ (k + 1) ∣ n
    rw [pow_succ, hm]
    exact Nat.mul_dvd_mul_left _ h
  have hvOne : v (m : K) = 1 := le_antisymm (finitePlace_natCast_le_one v m)
    (not_lt.mp ((finitePlace_natCast_lt_one_iff v m).not.mpr hmUnit))
  have hOne : finitePlacePadicAbsoluteValue v (m : K) = 1 := by
    change v (m : K) ^ finitePlaceNormExponent v = _
    rw [hvOne, Real.one_rpow]
  have hCast : (n : K) = (pᵥ : K) ^ k * (m : K) := by exact_mod_cast hm
  rw [hCast, map_mul, map_pow, finitePlacePadicAbsoluteValue_prime, hOne, mul_one,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, inv_pow]

private theorem finitePlacePadicAbsoluteValue_intCast (a : ℤ) :
    finitePlacePadicAbsoluteValue v (a : K) = ‖(a : ℚ_[pᵥ])‖ := by
  cases a with
  | ofNat n =>
    change finitePlacePadicAbsoluteValue v ((n : ℤ) : K) = ‖((n : ℤ) : ℚ_[pᵥ])‖
    rw [Int.cast_natCast, Int.cast_natCast]
    exact finitePlacePadicAbsoluteValue_natCast v n
  | negSucc n =>
    simpa only [Int.cast_negSucc, AbsoluteValue.map_neg, norm_neg, ← Nat.cast_succ] using
      finitePlacePadicAbsoluteValue_natCast v (n + 1)

/-- The normalized place extends the p-adic absolute value on all rational scalars. -/
theorem finitePlacePadicAbsoluteValue_ratCast (a : ℚ) :
    finitePlacePadicAbsoluteValue v (a : K) = ‖(a : ℚ_[pᵥ])‖ := by
  rw [Rat.cast_def, Rat.cast_def, IsAbsoluteValue.abv_div (finitePlacePadicAbsoluteValue v),
    norm_div, finitePlacePadicAbsoluteValue_intCast v, finitePlacePadicAbsoluteValue_natCast v]

end EValuesFactorization
