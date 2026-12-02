import EValuesFactorization.ChristolResidueInterpolation
import EValuesFactorization.ChristolFallingCoefficients
import EValuesFactorization.TateDiskShift

/-! Evaluation of the analytic binomial character at a nilpotent residue. -/

noncomputable section

open Finset Polynomial
open scoped NNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {p : ℕ} [Fact p.Prime] {s : ℝ≥0} [Fact (0 < s)] {r : ℕ}

private def taylorCoeffLinear (n : ℕ) : TateDisk K s →L[K] K where
  toLinearMap :=
    { toFun := fun a => PowerSeries.coeff K n (TateDisk.taylor s a)
      map_add' := by
        intro a b
        simp only [map_add]
      map_smul' := by
        intro c a
        change PowerSeries.coeff K n (TateDisk.taylor s (c • a)) =
          c • PowerSeries.coeff K n (TateDisk.taylor s a)
        rw [Algebra.smul_def c a, map_mul, TateDisk.taylor_algebraMap,
          PowerSeries.coeff_C_mul, smul_eq_mul] }
  cont := (PowerSeries.WithPiTopology.continuous_coeff K n).comp (TateDisk.continuous_taylor s)

private def taylorNilpotentEntry (N : Matrix (Fin r) (Fin r) K) (d : ℕ) (i j : Fin r) :
    TateDisk K s →L[K] K :=
  ∑ a ∈ range (d + 1), (N ^ a) i j • taylorCoeffLinear a

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem aeval_eq_sum_of_nilpotent {N : Matrix (Fin r) (Fin r) K} {d : ℕ}
    (hN : N ^ (d + 1) = 0) (P : K[X]) :
    aeval N P = ∑ a ∈ range (d + 1), P.coeff a • N ^ a := by
  let D := max (d + 1) (P.natDegree + 1)
  have hD₁ : d + 1 ≤ D := le_max_left _ _
  have hD₂ : P.natDegree < D := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  rw [aeval_eq_sum_range' hD₂]
  symm
  refine sum_subset (range_mono hD₁) fun a _ ha => ?_
  have hd : d + 1 ≤ a := Nat.le_of_not_gt (fun h => ha (mem_range.mpr h))
  have hPow : N ^ a = 0 := by
    rw [show a = d + 1 + (a - (d + 1)) from (Nat.add_sub_of_le hd).symm, pow_add, hN, zero_mul]
  rw [hPow, smul_zero]

private theorem taylorNilpotentEntry_coe {N : Matrix (Fin r) (Fin r) K} {d : ℕ}
    (hN : N ^ (d + 1) = 0) (P : GaussPolynomial K s) (i j : Fin r) :
    taylorNilpotentEntry N d i j (P : TateDisk K s) = (aeval N (P : K[X])) i j := by
  rw [aeval_eq_sum_of_nilpotent hN]
  simp only [taylorNilpotentEntry, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, taylorCoeffLinear, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, TateDisk.coeff_taylor_coe, smul_eq_mul, mul_comm]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem aeval_descPochhammer_shift (N : Matrix (Fin r) (Fin r) K) (m n : ℕ) :
    aeval N ((descPochhammer K n).comp (X + C (m : K))) =
      shiftedResidueFallingProduct N m n := by
  rw [aeval_comp]
  simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  induction n with
  | zero => simp [shiftedResidueFallingProduct]
  | succ n ih =>
    rw [descPochhammer_succ_right, map_mul, ih, map_sub, aeval_X, aeval_natCast,
      shiftedResidueFallingProduct, sub_smul, ← add_sub_assoc]
    rw [← map_natCast (algebraMap K (Matrix (Fin r) (Fin r) K)), Algebra.algebraMap_eq_smul_one]

variable [NormedAlgebra ℚ_[p] K] [CharZero K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]

omit [CharZero K] in
private theorem taylorNilpotentEntry_shift_coe {N : Matrix (Fin r) (Fin r) K} {d : ℕ}
    (hN : N ^ (d + 1) = 0) {c : K} (hc : ‖c‖₊ ≤ s) (P : GaussPolynomial K s) (i j : Fin r) :
    taylorNilpotentEntry N d i j (TateDisk.shift hc (P : TateDisk K s)) =
      (aeval (N + c • 1) (P : K[X])) i j := by
  rw [TateDisk.shift_coe, taylorNilpotentEntry_coe hN, Polynomial.taylor_apply, aeval_comp]
  simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

set_option maxHeartbeats 1000000 in
/-- The shifted falling series evaluated at a nilpotent matrix is the
scalar matrix dictated by the root character. The proof uses the entire
small-exponent analytic disk, so it applies to any nilpotency index. -/
theorem hasSum_shiftedResidueFallingProduct_of_scalar_add_nilpotent {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {N : Matrix (Fin r) (Fin r) K} {d : ℕ} (hN : N ^ (d + 1) = 0)
    {c : K} (hc : ‖c‖₊ ≤ ((p : ℝ≥0)⁻¹)) (m : ℕ) (i j : Fin r) :
    HasSum (fun n => ((ζ - 1) ^ n / (n.factorial : K)) *
        shiftedResidueFallingProduct (N + c • 1) m n i j)
      (ζ ^ m * (1 : Matrix (Fin r) (Fin r) K) i j) := by
  let T := TateDisk K ((p : ℝ≥0)⁻¹)
  let g : T →L[K] T := ⟨(TateDisk.shift hc).toLinearMap, TateDisk.continuous_shift hc⟩
  let f : T →L[K] K := (taylorNilpotentEntry N d i j).comp g
  have hApp (a : T) : f a = taylorNilpotentEntry N d i j (TateDisk.shift hc a) := rfl
  have h : f (christolResidueSeries ζ m) = ζ ^ m * (1 : Matrix (Fin r) (Fin r) K) i j := by
    rw [christolResidueSeries_eq_algebraMap hζ, hApp, AlgHom.commutes]
    let P : GaussPolynomial K ((p : ℝ≥0)⁻¹) := C (ζ ^ m)
    change taylorNilpotentEntry N d i j (P : TateDisk K ((p : ℝ≥0)⁻¹)) = _
    rw [taylorNilpotentEntry_coe hN, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_apply, smul_eq_mul]
  have hSum := f.hasSum (summable_christol_residueDisk hζ m).hasSum
  change HasSum _ (f (christolResidueSeries ζ m)) at hSum
  rw [h] at hSum
  simpa only [map_smul, smul_eq_mul, hApp, taylorNilpotentEntry_shift_coe hN, aeval_descPochhammer_shift]
    using hSum

end EValuesFactorization
