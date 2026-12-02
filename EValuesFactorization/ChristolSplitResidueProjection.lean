import EValuesFactorization.ChristolResidueInterpolation
import EValuesFactorization.TateDiskMatrixEvaluation
import EValuesFactorization.ChristolFallingCoefficients

/-! Analytic root-character evaluation at any split residue with small spectrum. -/

noncomputable section

open Polynomial
open scoped NNReal PowerSeries

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [CharZero K] [CompleteSpace K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Fact (0 < ((p : ℝ≥0)⁻¹))] {r : ℕ}

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] in
private theorem aeval_shiftedFalling (M : Matrix (Fin r) (Fin r) K) (m n : ℕ) :
    aeval M ((descPochhammer K n).comp (X + C (m : K))) =
      shiftedResidueFallingProduct M m n := by
  rw [aeval_comp]
  simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  induction n with
  | zero => simp [shiftedResidueFallingProduct]
  | succ n ih =>
    rw [descPochhammer_succ_right, map_mul, ih, map_sub, aeval_X, aeval_natCast,
      shiftedResidueFallingProduct, sub_smul, ← add_sub_assoc]
    rw [← map_natCast (algebraMap K (Matrix (Fin r) (Fin r) K)), Algebra.algebraMap_eq_smul_one]

set_option maxHeartbeats 1300000 in
/-- The root-character series converges entrywise to a scalar at every
matrix whose characteristic polynomial splits with roots in the small
exponent disk. The proof works directly with its characteristic polynomial. -/
theorem hasSum_shiftedResidueFallingProduct_of_smallSpectrum {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (M : Matrix (Fin r) (Fin r) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹)) (m : ℕ) (i j : Fin r) :
    HasSum (fun n => ((ζ - 1) ^ n / (n.factorial : K)) * shiftedResidueFallingProduct M m n i j)
      (ζ ^ m * (1 : Matrix (Fin r) (Fin r) K) i j) := by
  let s : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hMonic : M.charpoly.Monic := M.charpoly_monic
  have hNorm := gaussNNNorm_eq_pow_of_splits_of_roots_le (Fact.out : 0 < s) hMonic hSplit hRoots
  have hAnn := M.aeval_self_charpoly
  let F : TateDisk K s →+* Matrix (Fin r) (Fin r) K :=
    TateDisk.evalMatrix M hMonic hNorm hAnn
  let entry : Matrix (Fin r) (Fin r) K →+ K :=
    { toFun := fun A => A i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hEntry : Continuous entry := by
    change Continuous (fun A : Matrix (Fin r) (Fin r) K => A i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hCont : Continuous (entry.comp F.toAddMonoidHom) :=
    hEntry.comp (TateDisk.continuous_evalMatrix M hMonic hNorm hAnn)
  have hConst (a : K) : F (algebraMap K (TateDisk K s) a) = a • 1 := by
    let P : GaussPolynomial K s := C a
    change (TateDisk.evalMatrix M hMonic hNorm hAnn) (P : TateDisk K s) = _
    rw [TateDisk.evalMatrix_coe, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hTerm (n : ℕ) :
      let P : GaussPolynomial K s := (descPochhammer K n).comp (X + C (m : K))
      let a := (ζ - 1) ^ n / (n.factorial : K)
      (entry.comp F.toAddMonoidHom) (a • (P : TateDisk K s)) =
        a * shiftedResidueFallingProduct M m n i j := by
    dsimp only
    rw [Algebra.smul_def, AddMonoidHom.comp_apply]
    change (F (algebraMap K (TateDisk K s) _ * _)) i j = _
    rw [map_mul, hConst, smul_mul_assoc, one_mul]
    change ((_) • TateDisk.evalMatrix M hMonic hNorm hAnn _) i j = _
    rw [TateDisk.evalMatrix_coe, aeval_shiftedFalling, Matrix.smul_apply, smul_eq_mul]
  have hValue : (entry.comp F.toAddMonoidHom) (christolResidueSeries ζ m) =
      ζ ^ m * (1 : Matrix (Fin r) (Fin r) K) i j := by
    rw [christolResidueSeries_eq_algebraMap hζ]
    change (F (algebraMap K (TateDisk K s) _)) i j = _
    rw [hConst, Matrix.smul_apply, smul_eq_mul]
  have hSum := (summable_christol_residueDisk hζ m).hasSum.map
    (entry.comp F.toAddMonoidHom) hCont
  change HasSum _ ((entry.comp F.toAddMonoidHom) (christolResidueSeries ζ m)) at hSum
  rw [hValue] at hSum
  exact hSum.congr_fun (fun n => (hTerm n).symm)

end EValuesFactorization
