import EValuesFactorization.ChristolAverageCoefficients
import EValuesFactorization.ChristolFallingCoefficients
import EValuesFactorization.ChristolScalarProjection

/-! The analytic weak Frobenius projector for diagonal p-divisible residues. -/

noncomputable section

open Finset StrictEUnit
open scoped NNReal ENNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [Fact (0 < (1 : ℝ≥0))] {r : ℕ}

/-- Form the analytic Frobenius matrix by applying the scalar Tate-disk
construction to every entry. -/
def christolFrobeniusMatrix (p : ℕ) (ζ : K) (A : ℕ → Matrix (Fin r) (Fin r) (TateDisk K 1)) :
    Matrix (Fin r) (Fin r) (TateDisk K 1) :=
  Matrix.of fun i j => christolFrobeniusAverage p ζ (fun n => A n i j)

set_option maxHeartbeats 1000000 in
/-- The product with a formal reduction has entry coefficients given by the
matrix version of the convergent averaged coefficient formula. -/
theorem coeff_christolFrobeniusMatrix_mul (p : ℕ) [Fact p.Prime] [CharZero K]
    [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (A : ℕ → Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (A n i j) / (n.factorial : E))).radius)
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (m : ℕ) (i j : Fin r) :
    PowerSeries.coeff K m (((TateDisk.taylor 1).mapMatrix (christolFrobeniusMatrix p ζ A) * Y) i j) =
      (p : K)⁻¹ * ∑ a ∈ range p, ∑' n, ((ζ ^ a - 1) ^ n / (n.factorial : K)) *
        PowerSeries.coeff K m (((TateDisk.taylor 1).mapMatrix (A n) * Y) i j) := by
  have hEach (k : Fin r) :
      PowerSeries.coeff K m (TateDisk.taylor 1
        (christolFrobeniusAverage p ζ (fun n => A n i k)) * Y k j) =
        (p : K)⁻¹ * ∑ a ∈ range p, ∑' n, ((ζ ^ a - 1) ^ n / (n.factorial : K)) *
          PowerSeries.coeff K m (TateDisk.taylor 1 (A n i k) * Y k j) :=
    coeff_christolFrobeniusAverage_mul p f hf (fun n => A n i k)
      (hSoluble i k) ζ hζ (Y k j) m
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum,
    christolFrobeniusMatrix, Matrix.of_apply, hEach]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  simp_rw [Finset.mul_sum]
  symm
  apply Summable.tsum_finsetSum
  intro k _
  let c := taylorMulCoeff (Y k j) m
  have h := c.summable
    (summable_christol_shifted_terms p f hf (fun n => A n i k) (hSoluble i k) ζ hζ a
      (mem_range.mp ha))
  simpa only [map_smul, smul_eq_mul] using h

omit [IsUltrametricDist K] [CompleteSpace K] [Fact (0 < (1 : ℝ≥0))] in
private theorem shiftedResidueFallingProduct_diagonal (a : Fin r → K) (m n : ℕ) :
    shiftedResidueFallingProduct (Matrix.diagonal a) m n =
      Matrix.diagonal (fun j => (descPochhammer K n).eval (a j + (m : K))) := by
  induction n with
  | zero => simp [shiftedResidueFallingProduct]
  | succ n ih =>
    rw [shiftedResidueFallingProduct, ih, Matrix.smul_one_eq_diagonal, Matrix.diagonal_add,
      Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    simp only [Pi.add_apply, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_natCast]
    ring

set_option maxHeartbeats 1200000 in
/-- For a diagonal residue whose eigenvalues lie in `pℤₚ`, the weak
Frobenius matrix applied to the formal reduction keeps precisely the
coefficients in degrees divisible by `p`. -/
theorem coeff_christolFrobeniusMatrix_mul_of_diagonalResidue (p : ℕ) [Fact p.Prime]
    [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (A : ℕ → Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (A n i j) / (n.factorial : E))).radius)
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (G Y : Matrix (Fin r) (Fin r) K⟦X⟧) (a : Fin r → ℤ_[p])
    (hA : ∀ n, (TateDisk.taylor 1).mapMatrix (A n) = powerSeriesEulerFallingConnection G n)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix
      (Matrix.diagonal (fun j => algebraMap ℤ_[p] K ((p : ℤ_[p]) * a j))))
    (m : ℕ) (i j : Fin r) :
    PowerSeries.coeff K m (((TateDisk.taylor 1).mapMatrix (christolFrobeniusMatrix p ζ A) * Y) i j) =
      if p ∣ m then PowerSeries.coeff K m (Y i j) else 0 := by
  classical
  rw [coeff_christolFrobeniusMatrix_mul p f hf A hSoluble ζ hζ Y m i j]
  have hCoeff (n : ℕ) :
      PowerSeries.coeff K m (((TateDisk.taylor 1).mapMatrix (A n) * Y) i j) =
        PowerSeries.coeff K m (Y i j) *
          (descPochhammer K n).eval (algebraMap ℤ_[p] K ((p : ℤ_[p]) * a j + (m : ℤ_[p]))) := by
    change (((TateDisk.taylor 1).mapMatrix (A n) * Y).map (PowerSeries.coeff K m)) i j = _
    rw [hA, coeff_eulerFallingConnection_mul_reduction G Y _ hY,
      shiftedResidueFallingProduct_diagonal, Matrix.mul_diagonal, map_add, map_natCast]
    rfl
  simp_rw [hCoeff]
  have hReorder (b d : K) : b * (PowerSeries.coeff K m (Y i j) * d) =
      PowerSeries.coeff K m (Y i j) * (b * d) := by ring
  simp_rw [hReorder, tsum_mul_left]
  rw [← Finset.mul_sum, mul_left_comm, average_tsum_descPochhammer_primitiveRoot_sub_one hζ]
  split_ifs <;> simp

end EValuesFactorization
