import EValuesFactorization.ChristolAverageConvergence
import EValuesFactorization.TateDiskTaylor

/-! Coefficients of an analytic Frobenius average acting on a formal reduction. -/

noncomputable section

open Finset
open scoped NNReal ENNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [Fact (0 < (1 : ℝ≥0))]

/-- Taking a given coefficient after multiplying by a fixed formal series
is a continuous linear functional on the Tate disk. -/
def taylorMulCoeffAt (ρ : ℝ≥0) [Fact (0 < ρ)] (Y : K⟦X⟧) (m : ℕ) : TateDisk K ρ →L[K] K where
  toLinearMap :=
    { toFun := fun a => PowerSeries.coeff K m (TateDisk.taylor ρ a * Y)
      map_add' := by
        intro a b
        rw [map_add (TateDisk.taylor ρ), add_mul, map_add (PowerSeries.coeff K m)]
      map_smul' := by
        intro c a
        change PowerSeries.coeff K m (TateDisk.taylor ρ (c • a) * Y) =
          c • PowerSeries.coeff K m (TateDisk.taylor ρ a * Y)
        rw [Algebra.smul_def c a, map_mul (TateDisk.taylor ρ), TateDisk.taylor_algebraMap, mul_assoc,
          PowerSeries.coeff_C_mul, smul_eq_mul] }
  cont := (PowerSeries.WithPiTopology.continuous_coeff K m).comp
    ((TateDisk.continuous_taylor ρ).mul continuous_const)

/-- The unit disk specialization of coefficient extraction after multiplication. -/
def taylorMulCoeff (Y : K⟦X⟧) (m : ℕ) : TateDisk K 1 →L[K] K :=
  taylorMulCoeffAt 1 Y m

set_option maxHeartbeats 800000 in
/-- The averaged analytic gauge can be multiplied by a merely formal
reduction. Each resulting Taylor coefficient is the corresponding average of
the coefficient series. -/
theorem coeff_christolFrobeniusAverage_mul (p : ℕ) [Fact p.Prime]
    [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (A : ℕ → TateDisk K 1)
    (hSoluble : 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (A n) / (n.factorial : E))).radius)
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (Y : K⟦X⟧) (m : ℕ) :
    PowerSeries.coeff K m (TateDisk.taylor 1 (christolFrobeniusAverage p ζ A) * Y) =
      (p : K)⁻¹ * ∑ i ∈ range p, ∑' n, ((ζ ^ i - 1) ^ n / (n.factorial : K)) *
        PowerSeries.coeff K m (TateDisk.taylor 1 (A n) * Y) := by
  let c := taylorMulCoeff Y m
  change c (christolFrobeniusAverage p ζ A) = _
  rw [christolFrobeniusAverage, map_smul, smul_eq_mul, map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [c.map_tsum (summable_christol_shifted_terms p f hf A hSoluble ζ hζ i (mem_range.mp hi))]
  simp only [map_smul, smul_eq_mul]
  rfl

end EValuesFactorization
