import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.NumberTheory.Padics.MahlerBasis
import WideE.Laurent

/-! The unit-Gauss generic radius of a rank-one regular-singular connection. -/

noncomputable section

open Filter Polynomial LaurentPolynomial
open scoped Topology NNReal ENNReal

namespace EValuesFactorization

/-- The unit-radius Gauss norm of a Laurent polynomial. -/
def unitLaurentGaussNNNorm {K : Type*} [NormedField K] (f : LaurentPolynomial K) : ℝ≥0 :=
  f.support.sup fun i => ‖f i‖₊

@[simp] theorem unitLaurentGaussNNNorm_monomial {K : Type*} [NormedField K] (a : K) (i : ℤ) :
    unitLaurentGaussNNNorm (LaurentPolynomial.C a * T i) = ‖a‖₊ := by
  by_cases ha : a = 0
  · subst a
    simp [unitLaurentGaussNNNorm]
  · classical
    unfold unitLaurentGaussNNNorm
    rw [support_C_mul_T_of_ne_zero ha, Finset.sup_singleton, ← single_eq_C_mul_T,
      Finsupp.single_eq_same]

/-- The generic radius truncated at one, computed from the unit-radius Gauss
norms of the normalized Taylor coefficients. -/
def unitGaussTaylorRadius {K : Type*} [NormedField K] (g : ℕ → LaurentPolynomial K) : ℝ≥0∞ :=
  min 1 (liminf (fun n => (1 / (unitLaurentGaussNNNorm (g n) ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop)

section RankOne

variable {K : Type*} [Field K]

/-- The generic Taylor derivatives for the rank-one connection with coefficient a/w. -/
def rankOneRegularSingularTaylorDerivative (a : K) : ℕ → LaurentPolynomial K
  | 0 => 1
  | n + 1 => WideE.laurentDerivation (rankOneRegularSingularTaylorDerivative a n) +
    (LaurentPolynomial.C a * T (-1)) * rankOneRegularSingularTaylorDerivative a n

private theorem laurentMonomial_mul (a b : K) (i j : ℤ) :
    (LaurentPolynomial.C a * T i) * (LaurentPolynomial.C b * T j) =
      LaurentPolynomial.C (a * b) * T (i + j) := by
  rw [map_mul, T_add]
  ring

/-- The iterated connection coefficient is the falling Pochhammer monomial. -/
theorem rankOneRegularSingularTaylorDerivative_eq (a : K) (n : ℕ) :
    rankOneRegularSingularTaylorDerivative a n =
      LaurentPolynomial.C ((descPochhammer K n).eval a) * T (-(n : ℤ)) := by
  induction n with
  | zero => simp [rankOneRegularSingularTaylorDerivative]
  | succ n ih =>
    rw [rankOneRegularSingularTaylorDerivative, ih, WideE.laurentDerivation_monomial,
      laurentMonomial_mul, descPochhammer_succ_eval]
    have h₁ : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    have h₂ : (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [h₁, h₂, ← add_mul, ← map_add]
    congr 2
    push_cast
    ring

/-- The normalized coefficient of the horizontal Taylor solution at a generic point. -/
def rankOneRegularSingularTaylorCoefficient (a : K) (n : ℕ) : LaurentPolynomial K :=
  LaurentPolynomial.C ((n.factorial : K)⁻¹) * rankOneRegularSingularTaylorDerivative a n

theorem rankOneRegularSingularTaylorCoefficient_eq (a : K) (n : ℕ) :
    rankOneRegularSingularTaylorCoefficient a n =
      LaurentPolynomial.C (((descPochhammer K n).eval a) / (n.factorial : K)) * T (-(n : ℤ)) := by
  rw [rankOneRegularSingularTaylorCoefficient, rankOneRegularSingularTaylorDerivative_eq,
    ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm ((n.factorial : K)⁻¹)]

end RankOne

section Radius

variable {K : Type*} [NontriviallyNormedField K]

/-- For the rank-one monomial connection the generic radius reduces to the
ordinary radius of its scalar binomial series, truncated at one. -/
theorem rankOneRegularSingular_genericRadius_eq (a : K) :
    unitGaussTaylorRadius (rankOneRegularSingularTaylorCoefficient a) =
      min 1 (FormalMultilinearSeries.ofScalars K
        (fun n => ((descPochhammer K n).eval a) / (n.factorial : K))).radius := by
  rw [unitGaussTaylorRadius, FormalMultilinearSeries.radius_eq_liminf]
  congr 2
  funext n
  have hNorm : ‖FormalMultilinearSeries.ofScalars K
      (fun j => ((descPochhammer K j).eval a) / (j.factorial : K)) n‖₊ =
      ‖((descPochhammer K n).eval a) / (n.factorial : K)‖₊ :=
    NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm K _ n)
  rw [hNorm, rankOneRegularSingularTaylorCoefficient_eq, unitLaurentGaussNNNorm_monomial]

/-- The ordinary Frobenius prefactor of the pure monomial connection is the constant one. -/
theorem rankOneRegularSingular_prefactor_radius :
    (FormalMultilinearSeries.ofScalars K (fun n => if n = 0 then (1 : K) else 0)).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
  exact if_neg hn.ne'

end Radius

section Padic

variable {p : ℕ} [Fact p.Prime]

private theorem padic_falling_div_factorial_norm_le_one (a : ℤ_[p]) (n : ℕ) :
    ‖((descPochhammer ℚ_[p] n).eval (a : ℚ_[p])) / (n.factorial : ℚ_[p])‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))),
    descPochhammer_eval_eq_ascPochhammer]
  let b : ℤ_[p] := a - (n : ℤ_[p]) + 1
  let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hEval : f ((ascPochhammer ℤ_[p] n).eval b) = (ascPochhammer ℚ_[p] n).eval (f b) := by
    rw [← Polynomial.eval₂_at_apply f, ← Polynomial.eval_map, ascPochhammer_map]
  change ‖(ascPochhammer ℚ_[p] n).eval (f b)‖ ≤ ‖(n.factorial : ℚ_[p])‖
  rw [← hEval]
  exact PadicInt.norm_ascPochhammer_le n b

/-- A p-integral exponent gives generic radius one in the rank-one
regular-singular monomial case. -/
theorem rankOneRegularSingular_genericRadius_eq_one (a : ℤ_[p]) :
    unitGaussTaylorRadius (rankOneRegularSingularTaylorCoefficient (a : ℚ_[p])) = 1 := by
  rw [rankOneRegularSingular_genericRadius_eq, min_eq_left]
  change (↑(1 : ℝ≥0) : ℝ≥0∞) ≤ _
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
  exact padic_falling_div_factorial_norm_le_one a n

end Padic

end EValuesFactorization
