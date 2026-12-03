import EValuesFactorization.FormalEulerFrobeniusGauge
import EValuesFactorization.EulerReductionSmallDivisors
import EValuesFactorization.NilpotentEulerDivisors

/-! One quantitative Frobenius step for a nilpotent regular-singular reduction. -/

noncomputable section

open Finset IsUltrametricDist StrictEUnit
open scoped PowerSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype ι] [DecidableEq ι]

omit [IsUltrametricDist K] [Fintype ι] [DecidableEq ι] in
private theorem norm_coeff_upsample_le_prefix {p n : ℕ} (hp : 0 < p) (Z : Matrix ι ι K⟦X⟧)
    {C : ℝ} (hC : 0 ≤ C) (hZ : ∀ m ≤ n / p, ∀ i j, ‖PowerSeries.coeff K m (Z i j)‖ ≤ C)
    (m : ℕ) (hm : m ≤ n) (i j : ι) :
    ‖PowerSeries.coeff K m (upsamplePowerSeries p (Z i j))‖ ≤ C := by
  by_cases hd : p ∣ m
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_upsample_of_dvd hp]
    exact hZ k ((Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])) i j
  · rw [coeff_upsample_of_not_dvd _ hd, norm_zero]
    exact hC

omit [DecidableEq ι] in
/-- The ultrametric bound for a matrix product uses only coefficients in
the requested prefixes of its two factors. -/
theorem norm_coeff_matrix_mul_le_of_prefix {n : ℕ}
    (V Z : Matrix ι ι K⟦X⟧) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m (V i j)‖ ≤ a)
    (hZ : ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m (Z i j)‖ ≤ b) :
    ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m ((V * Z) i j)‖ ≤ a * b := by
  intro m hm i j
  simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro u hu
  rw [norm_mul]
  have hSum := mem_antidiagonal.mp hu
  exact mul_le_mul (hV u.1 (by omega) i k) (hZ u.2 (by omega) k j) (norm_nonneg _) ha

omit [IsUltrametricDist K] [DecidableEq ι] in
private theorem norm_natCast_eq_one_of_not_dvd (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hPos : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hVal := padicValNat.eq_zero_of_not_dvd hm
  have hNorm := Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hPos : (m : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_natCast, hVal] at hNorm
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  simpa only [Nat.cast_zero, neg_zero, zpow_zero] using hNorm

set_option maxHeartbeats 1500000 in
/-- From a coefficientwise integral connection with nilpotent residue, the
Frobenius step bounds the descended connection by `p`. A coefficient prefix
of the original solution is bounded by the descended prefix of length
`n / p`, with norm loss at most one. -/
theorem exists_integralEulerFrobenius_prefix_descent
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (G Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ 1) :
    let Z := Y.map (downsamplePowerSeries p)
    ∃ B : Matrix ι ι K⟦X⟧,
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      Z.map powerSeriesEuler = B * Z - Z * (PowerSeries.C K).mapMatrix ((p : K)⁻¹ • M) ∧
      IsNilpotent ((p : K)⁻¹ • M) ∧
      (∀ m i j, ‖PowerSeries.coeff K m (B i j)‖ ≤ p) ∧
      ∀ (n : ℕ) (C : ℝ), 0 ≤ C →
        (∀ m ≤ n / p, ∀ i j, ‖PowerSeries.coeff K m (Z i j)‖ ≤ C) →
        ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m (Y i j)‖ ≤ C := by
  let Z := Y.map (downsamplePowerSeries p)
  have hp := (Fact.out : p.Prime).pos
  have hNormp : ‖((p : K)⁻¹)‖ = p := by
    rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', padicNormE.norm_p, inv_inv]
  have hpK : (p : K) ≠ 0 := by
    intro h
    rw [h, inv_zero, norm_zero] at hNormp
    exact (Nat.cast_pos.mpr hp : (0 : ℝ) < p).ne hNormp
  obtain ⟨V, A, D, hVZ, hEq, hV₀, hZ₀, hA₀, hG₀, hVSupp, hASupp, hD, hDZ⟩ :=
    exists_normalized_formalEulerGauge_descent hp G Y M hY₀ hY
  have hVconst : V.map (PowerSeries.coeff K 0) = 1 := by
    exact (Matrix.ext fun i j => PowerSeries.coeff_zero_eq_constantCoeff_apply (V i j)).trans hV₀
  have hAconst : A.map (PowerSeries.coeff K 0) = M := by
    exact (Matrix.ext fun i j => PowerSeries.coeff_zero_eq_constantCoeff_apply (A i j)).trans hA₀
  have hGconst : G.map (PowerSeries.coeff K 0) = M := by
    exact (Matrix.ext fun i j => PowerSeries.coeff_zero_eq_constantCoeff_apply (G i j)).trans hG₀
  have hDet (m : ℕ) (hm : ¬ p ∣ m) :
      ‖(Matrix.scalar (ι × ι) (m : K) - eulerCommutatorMatrix M).det‖ = 1 :=
    norm_det_scalar_sub_eulerCommutatorMatrix_eq_one_of_isNilpotent M hNil _
      (norm_natCast_eq_one_of_not_dvd (K := K) p hm)
  have hNorm := norm_supportedEulerGauge_coeff_le_one p V A G M hEq hVconst hAconst hGconst
    hG hVSupp hASupp hDet
  let B : Matrix ι ι K⟦X⟧ := (p : K)⁻¹ • D
  refine ⟨B, hZ₀, ?_, ?_, ?_, ?_⟩
  · have hScale := congrArg (fun Q : Matrix ι ι K⟦X⟧ => (p : K)⁻¹ • Q) hDZ
    change (p : K)⁻¹ • (D * Z) =
      (p : K)⁻¹ • ((p : K) • Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) at hScale
    rw [smul_add, smul_smul, inv_mul_cancel₀ hpK, one_smul, ← smul_mul_assoc, ← Matrix.mul_smul] at hScale
    have hC : (p : K)⁻¹ • (PowerSeries.C K).mapMatrix M =
        (PowerSeries.C K).mapMatrix ((p : K)⁻¹ • M) := by
      ext i j : 1
      change (p : K)⁻¹ • PowerSeries.C K (M i j) = PowerSeries.C K ((p : K)⁻¹ * M i j)
      rw [PowerSeries.smul_eq_C_mul, map_mul]
    rw [hC] at hScale
    change Z.map powerSeriesEuler = B * Z - _
    rw [hScale, add_sub_cancel_right]
  · obtain ⟨m, hm⟩ := hNil
    exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
  · intro m i j
    change ‖PowerSeries.coeff K m ((p : K)⁻¹ • D i j)‖ ≤ _
    rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul, hNormp, hD, coeff_downsamplePowerSeries]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hNorm _ _ _).2
  · intro n C hC hZ
    rw [hVZ]
    simpa only [one_mul] using norm_coeff_matrix_mul_le_of_prefix V
      (Z.map (upsamplePowerSeries p)) zero_le_one hC
      (fun m _ i j => (hNorm m i j).1) (norm_coeff_upsample_le_prefix hp Z hC hZ)

end EValuesFactorization
