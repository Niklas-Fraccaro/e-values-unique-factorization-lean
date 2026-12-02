import EValuesFactorization.ChristolNilpotentProjection
import EValuesFactorization.ChristolSemisimpleProjection
import EValuesFactorization.TateEulerFallingConnection

/-! The weak Frobenius coefficient projector for a regular-singular residue with one eigenvalue. -/

noncomputable section

open Finset StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [Fact (0 < (1 : ℝ≥0))] {r : ℕ}

set_option maxHeartbeats 1500000 in
/-- The weak Frobenius average is a projector on the formal reduction when
the residue is a small scalar plus an arbitrary nilpotent matrix. The analytic
falling sequence is built from the given connection inside the unit disk. -/
theorem coeff_christolFrobeniusMatrix_mul_of_scalar_add_nilpotent
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    {N : Matrix (Fin r) (Fin r) K} {d : ℕ} (hN : N ^ (d + 1) = 0)
    {c : K} (hc : ‖c‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix (N + c • 1))
    (m : ℕ) (i j : Fin r) :
    PowerSeries.coeff K m (((TateDisk.taylor 1).mapMatrix
      (christolFrobeniusMatrix p ζ (TateDisk.eulerFallingConnection G)) * Y) i j) =
      if p ∣ m then PowerSeries.coeff K m (Y i j) else 0 := by
  rw [coeff_christolFrobeniusMatrix_mul p f hf _ hSoluble ζ hζ Y m i j]
  let y := Y.map (PowerSeries.coeff K m)
  let B (n : ℕ) := shiftedResidueFallingProduct (N + c • 1) m n
  have hCoeff (n : ℕ) :
      PowerSeries.coeff K m (((TateDisk.taylor 1).mapMatrix (TateDisk.eulerFallingConnection G n) * Y)
        i j) = (y * B n) i j := by
    change (((TateDisk.taylor 1).mapMatrix (TateDisk.eulerFallingConnection G n) * Y).map
      (PowerSeries.coeff K m)) i j = _
    rw [TateDisk.taylor_eulerFallingConnection, coeff_eulerFallingConnection_mul_reduction _ Y _ hY]
  simp_rw [hCoeff]
  have hp : p.Prime := Fact.out
  have hEval (a : ℕ) (ha : a ∈ range p) :
      (∑' n : ℕ, ((ζ ^ a - 1) ^ n / (n.factorial : K)) * (y * B n) i j) =
        (ζ ^ a) ^ m * y i j := by
    by_cases h : a = 0
    · subst a
      simp only [pow_zero, one_pow, sub_self, one_mul]
      rw [tsum_eq_single 0]
      · simp [B, shiftedResidueFallingProduct]
      · intro n hn
        simp [zero_pow hn]
    · have hcop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt (mem_range.mp ha)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd))).symm
      let w (n : ℕ) := (ζ ^ a - 1) ^ n / (n.factorial : K)
      have hEach (k : Fin r) : HasSum (fun n => w n * (y i k * B n k j))
          ((ζ ^ a) ^ m * (y i k * (1 : Matrix (Fin r) (Fin r) K) k j)) := by
        have hSum := (hasSum_shiftedResidueFallingProduct_of_scalar_add_nilpotent
          (hζ.pow_of_coprime a hcop) hN hc m k j).mul_left (y i k)
        convert hSum using 1
        · funext n
          change w n * (y i k * B n k j) = y i k * (w n * B n k j)
          ac_rfl
        · ac_rfl
      have hTotal := hasSum_sum (s := (univ : Finset (Fin r))) (fun k _ => hEach k)
      simpa only [w, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_one] using hTotal.tsum_eq
  rw [Finset.sum_congr rfl hEval, ← Finset.sum_mul, ← mul_assoc, average_primitiveRoot_pow hζ hp.pos]
  split_ifs <;> simp [y]

set_option maxHeartbeats 1000000 in
/-- For a normalized reduction, the analytic weak Frobenius matrix in the
scalar-plus-nilpotent case has identity constant term. -/
theorem evalAtZero_christolFrobeniusMatrix_of_scalar_add_nilpotent
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    {N : Matrix (Fin r) (Fin r) K} {d : ℕ} (hN : N ^ (d + 1) = 0)
    {c : K} (hc : ‖c‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix (N + c • 1))
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    (TateDisk.evalAtZero 1).mapMatrix
      (christolFrobeniusMatrix p ζ (TateDisk.eulerFallingConnection G)) = 1 := by
  let H := christolFrobeniusMatrix p ζ (TateDisk.eulerFallingConnection G)
  let c₀ : Matrix (Fin r) (Fin r) K⟦X⟧ →+* Matrix (Fin r) (Fin r) K :=
    (PowerSeries.constantCoeff K).mapMatrix
  have h0 : c₀ ((TateDisk.taylor 1).mapMatrix H * Y) = c₀ Y := by
    apply Matrix.ext
    intro i j
    have h := coeff_christolFrobeniusMatrix_mul_of_scalar_add_nilpotent p f hf G hSoluble
      hζ Y hN hc hY 0 i j
    simpa only [dvd_zero, if_true, PowerSeries.coeff_zero_eq_constantCoeff_apply, H,
      c₀, RingHom.mapMatrix_apply, Matrix.map_apply] using h
  change c₀ Y = 1 at hY₀
  rw [map_mul, hY₀, mul_one] at h0
  apply Matrix.ext
  intro i j
  simpa only [c₀, RingHom.mapMatrix_apply, Matrix.map_apply, TateDisk.constantCoeff_taylor, H]
    using congrArg (fun M => M i j) h0

end EValuesFactorization
