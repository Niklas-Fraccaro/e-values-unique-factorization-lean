import EValuesFactorization.AnalyticEulerNormReduction
import EValuesFactorization.NormAdaptedNilpotentReduction
import EValuesFactorization.TateMeromorphicUnitBallDVR

/-! Quantitative norm adjustment by an analytic gauge on the Tate unit disk. -/

noncomputable section

open IsUltrametricDist StrictEUnit
open scoped NNReal Matrix

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

omit [Fact (0 < (1 : ℝ≥0))] in
private theorem norm_matrix_mul_le_of_bound {F ι : Type*} [NormedField F] [IsUltrametricDist F]
    [Fintype ι] (A B : Matrix ι ι F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : ι) :
    ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [_root_.norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

set_option maxHeartbeats 2300000 in
/-- An analytic Euler system with a nilpotent analytic reduction admits
an analytic change of basis making its connection integral. The original
connection bound controls the norm of the change of basis, and the inverse
change of basis is integral. -/
theorem exists_integral_analyticEulerGauge_of_nilpotent_reduction
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)).map euler =
      G * (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) -
      (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) *
        (algebraMap K (TateDisk K 1)).mapMatrix M)
    {n : ℕ} (hNil : M ^ n = 0)
    {C : ℝ} (hC : 1 ≤ C) (hG : ∀ i j, ‖G i j‖ ≤ C) :
    ∃ (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))ˣ)
      (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)),
      (U : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)).map euler +
        (U : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) * A =
          G * (U : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) ∧
      (∀ i j, ‖A i j‖ ≤ 1) ∧
      (∀ i j, ‖(U : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) i j‖ ≤ C ^ d) ∧
      ∀ i j, ‖(↑U⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) i j‖ ≤ 1 := by
  let F := UnitMeromorphicGaussField K
  let O := TateDisk K 1
  let J := Fin (d + 1)
  let θ := algebraMap O F
  let δ : Derivation K F F := unitMeromorphicGaussEulerDerivation
  let G₀ := θ.mapMatrix G
  let Y₀ := Units.map θ.mapMatrix.toMonoidHom Y
  let M₀ := θ.mapMatrix ((algebraMap K O).mapMatrix M)
  have hM₀ : M₀.map δ = 0 := by
    ext i j : 1
    change δ (θ (algebraMap K O (M i j))) = 0
    have hConst : euler (algebraMap K O (M i j)) = 0 := by
      apply taylor_injective (1 : ℝ≥0)
      rw [taylor_euler, taylor_algebraMap, map_zero]
      simp [powerSeriesEuler]
    rw [unitMeromorphicGaussEulerDerivation_algebraMap, hConst, map_zero]
  have hNil₀ : M₀ ^ n = 0 := by
    change (θ.mapMatrix ((algebraMap K O).mapMatrix M)) ^ n = 0
    rw [← map_pow, ← map_pow, hNil, map_zero, map_zero]
  have hY₀ : (Y₀ : Matrix J J F).map δ = G₀ * (Y₀ : Matrix J J F) - (Y₀ : Matrix J J F) * M₀ := by
    have h := congrArg θ.mapMatrix hY
    rw [map_sub, map_mul, map_mul] at h
    have hMap : (Y₀ : Matrix J J F).map δ = θ.mapMatrix ((Y : Matrix J J O).map euler) := by
      ext i j : 1
      exact unitMeromorphicGaussEulerDerivation_algebraMap ((Y : Matrix J J O) i j)
    exact hMap.trans h
  obtain ⟨π, hπ₀, hπ, hGap⟩ := exists_uniformizer_normGap_of_finiteDimensional_padic p (K := K)
  letI : IsDiscreteValuationRing (normUnitBall F) :=
    isDiscreteValuationRing_unitMeromorphicGaussField_of_normGap π hπ₀ hπ hGap
  have hG₀ (i j : J) : ‖G₀ i j‖ ≤ C := by
    change ‖θ (G i j)‖ ≤ C
    rw [norm_algebraMap_unitMeromorphicGaussField]
    exact hG i j
  obtain ⟨X, B, hX, hXNorm, hXi, hB⟩ := exists_normAdaptedGauge_of_nilpotent_reduction
    δ norm_unitMeromorphicGaussEulerDerivation_le G₀ Y₀ M₀ hM₀ hY₀ hNil₀ hC hG₀
  let F' := Meromorphic K 1
  let X' : (Matrix J J F')ˣ := X
  let hGauss := CompletedGaussField.isGaussPoint (K := K) (zero_lt_one : (0 : ℝ≥0) < 1)
  let e := evalMeromorphicAtGauss le_rfl hGauss
  have hXDet : (X' : Matrix J J F').det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp X'.isUnit |>.ne_zero
  obtain ⟨U, L, hFactor, hUnitL, hL, hLi⟩ :=
    exists_dworkChristolMatrixFactorization_atGauss_of_finiteDimensional_padic p hGauss
      (X' : Matrix J J F') hXDet
  let V := hUnitL.unit
  have hV : (V : Matrix J J F') = L := hUnitL.unit_spec
  have hVi : (↑V⁻¹ : Matrix J J F') = L⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hV]
    exact V.inv_mul
  obtain ⟨A, hA, hANorm⟩ := exists_analyticEuler_norm_bound_of_factorized_gauge le_rfl hGauss
    G B X' V U (by rwa [hV]) hX le_rfl hB hL (by simpa only [hVi] using hLi)
  let U₀ : Matrix J J F := θ.mapMatrix (U : Matrix J J O)
  let Ui : Matrix J J F := θ.mapMatrix (↑U⁻¹ : Matrix J J O)
  have hUU : U₀ * Ui = 1 := by
    change θ.mapMatrix _ * θ.mapMatrix _ = 1
    rw [← map_mul, U.mul_inv, map_one]
  let V₀ : (Matrix J J F)ˣ := V
  have hXFactor : (X : Matrix J J F) = U₀ * (V₀ : Matrix J J F) := by
    rwa [show (V₀ : Matrix J J F) = L from hV]
  have hFX : U₀ = (X : Matrix J J F) * (↑V₀⁻¹ : Matrix J J F) := by
    rw [hXFactor, mul_assoc, V₀.mul_inv, mul_one]
  have hFXi : Ui = (V₀ : Matrix J J F) * (↑X⁻¹ : Matrix J J F) := by
    have hLeft : IsUnit U₀ := U.isUnit.map θ.mapMatrix
    apply hLeft.mul_left_cancel
    rw [hUU, ← mul_assoc, ← hXFactor, X.mul_inv]
  refine ⟨U, A, hA, ?_, ?_, ?_⟩
  · intro i j
    simpa only [restrict_self_eq, RingHom.id_apply] using hANorm i j
  · intro i j
    rw [← norm_algebraMap_unitMeromorphicGaussField]
    change ‖U₀ i j‖ ≤ C ^ d
    rw [hFX]
    have h := norm_matrix_mul_le_of_bound (X : Matrix J J F) (↑V₀⁻¹ : Matrix J J F)
      (pow_nonneg (zero_le_one.trans hC) _) zero_le_one hXNorm
      (fun i j => by
        change ‖e ((↑V⁻¹ : Matrix J J F') i j)‖ ≤ 1
        simpa only [hVi] using hLi i j) i j
    simpa only [J, Fintype.card_fin, Nat.add_sub_cancel, mul_one] using h
  · intro i j
    rw [← norm_algebraMap_unitMeromorphicGaussField]
    change ‖Ui i j‖ ≤ 1
    rw [hFXi]
    simpa only [one_mul] using norm_matrix_mul_le_of_bound (V₀ : Matrix J J F) (↑X⁻¹ : Matrix J J F)
      zero_le_one zero_le_one (fun i j => by
        change ‖e ((V : Matrix J J F') i j)‖ ≤ 1
        simpa only [hV] using hL i j) hXi i j

end EValuesFactorization.TateDisk
