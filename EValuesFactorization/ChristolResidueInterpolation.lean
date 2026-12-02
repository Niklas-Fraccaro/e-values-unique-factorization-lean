import EValuesFactorization.ChristolResidueDisk
import EValuesFactorization.ChristolScalarProjection
import EValuesFactorization.TateDiskEvaluation

/-! Analytic constancy of the root-character on the small exponent disk. -/

noncomputable section

open Filter Polynomial
open scoped NNReal Topology

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [CharZero K] [CompleteSpace K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Fact (0 < ((p : ℝ≥0)⁻¹))]

/-- The analytic factorial-divided falling expansion in the exponent variable. -/
def christolResidueSeries (ζ : K) (m : ℕ) : TateDisk K ((p : ℝ≥0)⁻¹) :=
  ∑' n : ℕ,
    let P : GaussPolynomial K ((p : ℝ≥0)⁻¹) :=
      (descPochhammer K n).comp (X + C (m : K))
    ((ζ - 1) ^ n / (n.factorial : K)) • (P : TateDisk K ((p : ℝ≥0)⁻¹))

set_option maxHeartbeats 1000000 in
/-- The factorial-divided root-character is the constant `ζ^m` on
the whole exponent disk. In particular every higher Taylor coefficient
vanishes, which permits evaluation at nilpotent residues. -/
theorem christolResidueSeries_eq_algebraMap {ζ : K} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    christolResidueSeries ζ m = algebraMap K (TateDisk K ((p : ℝ≥0)⁻¹)) (ζ ^ m) := by
  let r : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hp : p.Prime := Fact.out
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr Fact.out
  have hNormP : ‖(p : K)‖ = (r : ℝ) := by
    change ‖(p : K)‖ = (p : ℝ)⁻¹
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', padicNormE.norm_p]
  have hr₁ : (r : ℝ) < 1 := by
    change (p : ℝ)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let x (k : ℕ) : K := (p : K) ^ (k + 2)
  have hx (k : ℕ) : ‖x k‖ < (r : ℝ) := by
    change ‖(p : K) ^ ((k + 1) + 1)‖ < _
    rw [norm_pow, hNormP, pow_succ]
    exact mul_lt_of_lt_one_left hr (pow_lt_one₀ hr.le hr₁ (Nat.succ_ne_zero k))
  have hT : Tendsto x atTop (𝓝[≠] (0 : K)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hDecay := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hNormP.trans_lt hr₁)
      exact hDecay.comp (tendsto_add_atTop_nat 2)
    · refine Eventually.of_forall fun k => ?_
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, x] using
        pow_ne_zero (k + 2) (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0)
  apply sub_eq_zero.mp
  refine TateDisk.eq_zero_of_evalTaylorAt_eq_zero_of_tendsto _ x hx hT (fun k => ?_)
  rw [map_sub, TateDisk.evalTaylorAt_algebraMap, sub_eq_zero]
  let ev := TateDisk.evalTaylorAt (x k) (hx k)
  change ev (christolResidueSeries ζ m) = _
  rw [christolResidueSeries, ev.map_tsum (summable_christol_residueDisk hζ m)]
  let y : ℤ_[p] := (p : ℤ_[p]) ^ (k + 1)
  have hX : x k + (m : K) = algebraMap ℤ_[p] K ((p : ℤ_[p]) * y + (m : ℤ_[p])) := by
    simp only [x, y, map_add, map_mul, map_pow, map_natCast]
    rw [pow_succ, mul_comm]
  rw [← tsum_mahler_primitiveRoot_sub_one hζ y m]
  apply tsum_congr
  intro n
  rw [map_smul]
  simp only [ev, TateDisk.evalTaylorAt_coe, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, hX, smul_eq_mul]
  rw [Algebra.smul_def, algebraMap_mahler_eq_descPochhammer_div]
  ring

end EValuesFactorization
