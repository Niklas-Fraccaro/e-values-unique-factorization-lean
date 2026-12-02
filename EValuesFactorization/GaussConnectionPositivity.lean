import EValuesFactorization.GaussCoefficientRadius
import EValuesFactorization.GenericRationalTaylor
import EValuesFactorization.PadicFactorialRate
import PolynomialConnectionClearing

/-! Positive generic radii from direct bounds on the cleared connection recurrence. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

private theorem gaussNNNorm_sum_bound {ι : Type*} (ρ : ℝ≥0) (s : Finset ι) (P : ι → K[X])
    (M : ℝ≥0) (h : ∀ i ∈ s, gaussNNNorm ρ (P i) ≤ M) :
    gaussNNNorm ρ (∑ i ∈ s, P i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (gaussNNNorm_add_le_max _ _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem gaussNNNorm_derivative_mul_le (ρ : ℝ≥0) (P : K[X]) :
    gaussNNNorm ρ P.derivative * ρ ≤ gaussNNNorm ρ P := by
  simpa only [hasseDeriv_one, pow_one] using gaussNNNorm_hasseDeriv_mul_pow_le ρ P 1

/-- In the Gauss norm the cleared iterates grow at most geometrically, with
one constant controlling the fixed denominator and coefficient numerators. -/
theorem gaussNNNorm_polynomialConnectionSequence_le
    {ρ : ℝ≥0} (hρ : 0 < ρ) (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (C : ℝ≥0) (hT : gaussNNNorm ρ T ≤ ρ * C) (hU : ∀ i j, gaussNNNorm ρ (U i j) ≤ C) :
    ∀ n i j, gaussNNNorm ρ (polynomialConnectionSequence T U n i j) ≤ C ^ n := by
  have hTd : gaussNNNorm ρ T.derivative ≤ C := by
    exact le_of_mul_le_mul_right
      ((gaussNNNorm_derivative_mul_le ρ T).trans (hT.trans_eq (mul_comm _ _))) hρ
  intro n
  induction n with
  | zero =>
      intro i j
      simp only [polynomialConnectionSequence, Matrix.one_apply, pow_zero]
      split_ifs
      · rw [← map_one (Polynomial.C : K →+* K[X]), gaussNNNorm_C, nnnorm_one]
      · simp
  | succ n ih =>
      intro i j
      let W := polynomialConnectionSequence T U n
      have hFirst : gaussNNNorm ρ (T * (W i j).derivative) ≤ C ^ (n + 1) := by
        rw [gaussNNNorm_mul hρ, pow_succ]
        calc
          _ ≤ (ρ * C) * gaussNNNorm ρ (W i j).derivative := mul_le_mul' hT le_rfl
          _ = (gaussNNNorm ρ (W i j).derivative * ρ) * C := by ring
          _ ≤ _ := mul_le_mul' ((gaussNNNorm_derivative_mul_le ρ (W i j)).trans (ih i j)) le_rfl
      have hNat : gaussNNNorm ρ (n : K[X]) ≤ 1 := by
        rw [← Polynomial.C_eq_natCast, gaussNNNorm_C]
        exact IsUltrametricDist.nnnorm_natCast_le_one K n
      have hSecond : gaussNNNorm ρ ((n : K[X]) * T.derivative * W i j) ≤ C ^ (n + 1) := by
        rw [gaussNNNorm_mul hρ, gaussNNNorm_mul hρ, pow_succ, mul_comm (C ^ n) C]
        exact mul_le_mul' ((mul_le_mul' hNat hTd).trans_eq (one_mul C)) (ih i j)
      have hThird : gaussNNNorm ρ (∑ l : Fin r, W i l * U l j) ≤ C ^ (n + 1) := by
        apply gaussNNNorm_sum_bound
        intro l _
        rw [gaussNNNorm_mul hρ, pow_succ]
        exact mul_le_mul' (ih i l) (hU l j)
      change gaussNNNorm ρ (T * (W i j).derivative - (n : K[X]) * T.derivative * W i j +
        ∑ l : Fin r, W i l * U l j) ≤ C ^ (n + 1)
      rw [sub_eq_add_neg]
      refine (gaussNNNorm_add_le_max _ _ _).trans (max_le ?_ hThird)
      exact (gaussNNNorm_add_le_max _ _ _).trans (max_le hFirst (by rw [gaussNNNorm_neg]; exact hSecond))

variable [CharZero K]

/-- A geometric lower bound for factorial norms gives positive generic radius
for every entry of the exact divided connection sequence. -/
theorem gaussSeriesCappedRadius_pos_of_factorial_bound (x : ℝ)
    (T : K[X]) (T₀ : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (s : ℝ≥0) (hs : 0 < s) (hFactorial : ∀ n : ℕ, s ^ n ≤ ‖(n.factorial : K)‖₊) (i j : Fin r) :
    0 < gaussSeriesCappedRadius (fun n =>
      algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
        algebraMap K[X] (RatFunc K) (T ^ n)) x := by
  let ρ := (Real.exp x).toNNReal
  have hρ : 0 < ρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
  let L := gaussNNNorm ρ T
  have hL : 0 < L := pos_iff_ne_zero.mpr (fun h => T₀ (eq_zero_of_gaussNNNorm_eq_zero hρ h))
  let C := max 1 (max (L / ρ)
    (Finset.univ.sup (fun ij : Fin r × Fin r => gaussNNNorm ρ (U ij.1 ij.2))))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hT : L ≤ ρ * C :=
    ((div_le_iff₀ hρ).mp ((le_max_left _ _).trans (le_max_right _ _))).trans_eq (mul_comm _ _)
  have hU (a b : Fin r) : gaussNNNorm ρ (U a b) ≤ C :=
    (Finset.le_sup (f := fun ij : Fin r × Fin r => gaussNNNorm ρ (U ij.1 ij.2))
      (Finset.mem_univ (a, b))).trans ((le_max_right _ _).trans (le_max_right _ _))
  let R := s * L / C
  have hR : 0 < R := div_pos (mul_pos hs hL) hC
  let c (n : ℕ) := algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
    algebraMap K[X] (RatFunc K) (T ^ n)
  have hWeight (n : ℕ) : gaussRationalNNNorm hρ (c n) * R ^ n ≤ 1 := by
    have hPow : gaussNNNorm ρ (T ^ n) = L ^ n := by
      rw [← gaussRationalNNNorm_algebraMap hρ (T ^ n), map_pow, map_pow,
        gaussRationalNNNorm_algebraMap]
    have hInv : ‖(n.factorial : K)‖₊⁻¹ ≤ (s ^ n)⁻¹ :=
      (inv_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
        (pow_pos hs n)).mpr (hFactorial n)
    have hW := gaussNNNorm_polynomialConnectionSequence_le hρ T U C hT hU n i j
    have hEq : gaussRationalNNNorm hρ (c n) =
        ‖(n.factorial : K)‖₊⁻¹ * gaussNNNorm ρ (polynomialConnectionSequence T U n i j) / L ^ n := by
      simp only [c, map_div₀, gaussRationalNNNorm_algebraMap, dividedPolynomialConnectionSequence,
        gaussNNNorm_mul hρ, gaussNNNorm_C, nnnorm_inv, hPow]
    rw [hEq]
    calc
      _ ≤ ((s ^ n)⁻¹ * C ^ n / L ^ n) * R ^ n := mul_le_mul' (div_le_div_of_nonneg_right
        (mul_le_mul' hInv hW) (zero_le _)) le_rfl
      _ = ((s⁻¹ * C / L) * R) ^ n := by
        rw [mul_pow (s⁻¹ * C / L) R, div_pow (s⁻¹ * C) L, mul_pow s⁻¹ C, inv_pow]
      _ = 1 := by
        have hCancel : (s⁻¹ * C / L) * R = 1 := by
          dsimp [R]
          field_simp [hs.ne', hL.ne', hC.ne']
        rw [hCancel, one_pow]
  let A (n : ℕ) : GaussRationalField K hρ := c n
  let F := FormalMultilinearSeries.ofScalars (GaussRationalField K hρ) A
  have hRadius : (R : ℝ≥0∞) ≤ F.radius := by
    apply F.le_radius_of_bound_nnreal 1
    intro n
    have hNorm : ‖F n‖₊ = gaussRationalNNNorm hρ (c n) :=
      NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm (GaussRationalField K hρ) A n)
    rw [hNorm]
    exact hWeight n
  change 0 < min (ENNReal.ofReal (Real.exp x)) F.radius
  exact lt_min (ENNReal.ofReal_pos.mpr (Real.exp_pos x)) ((ENNReal.coe_pos.mpr hR).trans_le hRadius)

section Padic

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] [CharZero K] in
/-- The elementary lower bound `p⁻ⁿ` for the norm of `n!` in a normed
extension of the p-adic field. -/
theorem inv_prime_pow_le_nnnorm_factorial (n : ℕ) :
    ((p : ℝ≥0)⁻¹) ^ n ≤ ‖(n.factorial : K)‖₊ := by
  have hp : p.Prime := Fact.out
  have hVal : padicValNat p n.factorial ≤ n := calc
    _ ≤ (p - 1) * padicValNat p n.factorial :=
      Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)
    _ = n - (p.digits n).sum := sub_one_mul_padicValNat_factorial n
    _ ≤ n := Nat.sub_le _ _
  have hPadic := Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_natCast] at hPadic
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast, coe_nnnorm,
    ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', hPadic, inv_pow, ← zpow_natCast,
    ← zpow_neg]
  have hZ : (padicValNat p n.factorial : ℤ) ≤ n := by exact_mod_cast hVal
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (neg_le_neg hZ)

include p in
/-- All entries of the exact rational connection sequence have positive capped
generic radius at every positive radius over a p-adic normed extension. -/
theorem gaussSeriesCappedRadius_pos_padic (x : ℝ)
    (T : K[X]) (T₀ : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) (i j : Fin r) :
    0 < gaussSeriesCappedRadius (fun n =>
      algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
        algebraMap K[X] (RatFunc K) (T ^ n)) x := by
  have hp : p.Prime := Fact.out
  exact gaussSeriesCappedRadius_pos_of_factorial_bound x T T₀ U (p : ℝ≥0)⁻¹
    (inv_pos.mpr (by exact_mod_cast hp.pos)) (inv_prime_pow_le_nnnorm_factorial p) i j

end Padic

end EValuesFactorization
