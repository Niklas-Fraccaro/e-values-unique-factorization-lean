import EValuesFactorization.ChristolAverageCoefficients
import EValuesFactorization.ChristolFallingCoefficients
import EValuesFactorization.ChristolSplitResidueProjection
import EValuesFactorization.TateEulerFallingConnection
import EValuesFactorization.TateRotationRowDescent

/-! The individual analytic transport from a point to its primitive-root rotation. -/

noncomputable section

open Finset StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [Fact (0 < (1 : ℝ≥0))] {r : ℕ}

/-- Sum of the analytic falling connection coefficients along one rotation. -/
def christolRotationMatrix {ρ : ℝ≥0} [Fact (0 < ρ)] (ζ : K)
    (A : ℕ → Matrix (Fin r) (Fin r) (TateDisk K ρ)) :
    Matrix (Fin r) (Fin r) (TateDisk K ρ) :=
  Matrix.of fun i j => ∑' n : ℕ, ((ζ - 1) ^ n / (n.factorial : K)) • A n i j

set_option maxHeartbeats 1500000 in
/-- Above the factorial radius, the analytic transport for a small split
residue acts on the reduction by rotating its formal argument. -/
theorem taylor_christolRotationMatrix_mul_of_radius_gt_factorialRadius
    {ρ : ℝ≥0} [Fact (0 < ρ)]
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K ρ →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K ρ))
    (hRadius : ∀ i j, (padicFactorialRadius p : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (M : Matrix (Fin r) (Fin r) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor ρ).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M) :
    (TateDisk.taylor ρ).mapMatrix (christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)) * Y =
      (PowerSeries.rescale ζ).mapMatrix Y := by
  let A := TateDisk.eulerFallingConnection G
  let w (n : ℕ) := (ζ - 1) ^ n / (n.factorial : K)
  let τ := TateDisk.taylor (K := K) ρ
  have hp : p.Prime := Fact.out
  have hSummable (i j : Fin r) : Summable fun n => w n • A n i j := by
    simpa only [w, pow_one] using
      summable_christol_shifted_terms_of_radius_gt_factorialRadius p f hf (fun n => A n i j)
        (hRadius i j) ζ hζ 1 hp.one_lt
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro m
  have hEach (k : Fin r) :
      PowerSeries.coeff K m (τ ((christolRotationMatrix ζ A) i k) * Y k j) =
        ∑' n, w n * PowerSeries.coeff K m (τ (A n i k) * Y k j) := by
    let c := taylorMulCoeffAt ρ (Y k j) m
    change c (∑' n, w n • A n i k) = _
    rw [c.map_tsum (hSummable i k)]
    simp only [map_smul, smul_eq_mul]
    rfl
  have hCoeff :
      PowerSeries.coeff K m ((τ.mapMatrix (christolRotationMatrix ζ A) * Y) i j) =
        ∑' n, w n * PowerSeries.coeff K m ((τ.mapMatrix (A n) * Y) i j) := by
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, hEach,
      Finset.mul_sum]
    symm
    apply Summable.tsum_finsetSum
    intro k _
    simpa only [map_smul, smul_eq_mul] using (taylorMulCoeffAt ρ (Y k j) m).summable (hSummable i k)
  let y := Y.map (PowerSeries.coeff K m)
  let B (n : ℕ) := shiftedResidueFallingProduct M m n
  have hFalling (n : ℕ) :
      PowerSeries.coeff K m ((τ.mapMatrix (A n) * Y) i j) = (y * B n) i j := by
    change (((TateDisk.taylor ρ).mapMatrix (TateDisk.eulerFallingConnection G n) * Y).map
      (PowerSeries.coeff K m)) i j = _
    rw [TateDisk.taylor_eulerFallingConnection, coeff_eulerFallingConnection_mul_reduction _ Y _ hY]
  have hEntry (k : Fin r) : HasSum (fun n => w n * (y i k * B n k j))
      (ζ ^ m * (y i k * (1 : Matrix (Fin r) (Fin r) K) k j)) := by
    have h := (hasSum_shiftedResidueFallingProduct_of_smallSpectrum hζ M hSplit hRoots m k j).mul_left (y i k)
    convert h using 1
    · funext n
      change w n * (y i k * B n k j) = y i k * (w n * B n k j)
      ac_rfl
    · ac_rfl
  have hTotal := hasSum_sum (s := (univ : Finset (Fin r))) (fun k _ => hEntry k)
  rw [hCoeff]
  simp_rw [hFalling]
  change (∑' n, w n * (y * B n) i j) = PowerSeries.coeff K m (PowerSeries.rescale ζ (Y i j))
  rw [PowerSeries.coeff_rescale]
  simpa only [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_one] using hTotal.tsum_eq

/-- On a soluble disk with small split residue, the analytic transport rotates
the formal argument of the regular-singular reduction. -/
theorem taylor_christolRotationMatrix_mul_of_smallSpectrum
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (M : Matrix (Fin r) (Fin r) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M) :
    (TateDisk.taylor 1).mapMatrix (christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)) * Y =
      (PowerSeries.rescale ζ).mapMatrix Y := by
  have hπ : (padicFactorialRadius p : ℝ≥0∞) < 1 := by
    exact_mod_cast padicFactorialRadius_lt_one p
  exact taylor_christolRotationMatrix_mul_of_radius_gt_factorialRadius p f hf G
    (fun i j => hπ.trans_le (hSoluble i j)) hζ Y M hSplit hRoots hY

/-- On a soluble disk with small split residue the analytic row module
decomposes into coordinate powers of the invariant rows of Christol transport. -/
theorem existsUnique_coordinateRows_of_christolRotation
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hζNorm : ‖ζ‖₊ = 1)
    (Y : Matrix (Fin r) (Fin r) K⟦X⟧) (M : Matrix (Fin r) (Fin r) K)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) (v : Fin r → TateDisk K 1) :
    let B := christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)
    ∃! w : Fin p → (Fin r → TateDisk K 1),
      (∀ n, TateDisk.rotationTransportRow hζNorm B (w n) = w n) ∧
      (∑ n : Fin p, (TateDisk.coordinateRow (K := K) (r := 1) ^ (n : ℕ)) (w n)) = v := by
  have hUnit : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hY₀, Matrix.det_one]; exact isUnit_one))
  have hp : p.Prime := Fact.out
  exact TateDisk.existsUnique_coordinateRows_of_rotationTransport hζNorm hζ hp.pos _ Y hUnit hY₀
    (taylor_christolRotationMatrix_mul_of_smallSpectrum p f hf G hSoluble hζ Y M hSplit hRoots hY) v

end EValuesFactorization
