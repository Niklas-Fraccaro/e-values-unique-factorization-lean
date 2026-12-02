import EValuesFactorization.ChristolFiniteIteration
import EValuesFactorization.ChristolOrdinaryRadius
import EValuesFactorization.DworkTateFactorization
import EValuesFactorization.NormedFieldResidue
import EValuesFactorization.AnalyticEulerReductionNormalization
import EValuesFactorization.SolubleMeromorphicEulerGauge

/-! Soluble regular-singular systems have full ordinary radius on a discretely valued unit disk. -/

noncomputable section

open StrictEUnit EValuesFactorization.TateDisk
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K k : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fact (0 < (1 : ℝ≥0))] [Field k]
  (red : normUnitBall K →+* k) (hSurj : Function.Surjective red)
  (hKernel : ∀ a : normUnitBall K, red a = 0 ↔ ‖(a : K)‖ < 1)
  (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1)
  (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K]

include hSurj hKernel hπ₀ hπ hGap in
set_option maxHeartbeats 2300000 in
/-- The meromorphic bound gives an analytic system with the same centered
radius and residue polynomial. -/
theorem exists_normalized_bounded_reduction_of_meromorphic_gauge {d : ℕ}
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
    {r : ℝ≥0} [Fact (0 < r)] (hs : r ≤ 1) (hr₁ : r = 1)
    {t : E} (ht : IsGaussPoint (K := K) r t)
    (S : IntegralTateEulerSystem (K := K) p d)
    (B : Matrix (Fin d) (Fin d) (Meromorphic K 1))
    (H : (Matrix (Fin d) (Fin d) (Meromorphic K 1))ˣ)
    (hH : (H : Matrix (Fin d) (Fin d) (Meromorphic K 1)).map meromorphicEuler +
      (H : Matrix (Fin d) (Fin d) (Meromorphic K 1)) * B =
      (algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix S.coefficient *
        (H : Matrix (Fin d) (Fin d) (Meromorphic K 1)))
    {c : ℝ} (hc : 1 ≤ c) (hB : ∀ i j, ‖evalMeromorphicAtGauss hs ht (B i j)‖ ≤ c) :
    ∃ (F : Matrix (Fin d) (Fin d) (TateDisk K 1)) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
      (M : Matrix (Fin d) (Fin d) K),
      (∀ i j, ‖F i j‖ ≤ c) ∧ (PowerSeries.constantCoeff K).mapMatrix Y = 1 ∧
      Y.map powerSeriesEuler = (taylor 1).mapMatrix F * Y - Y * (PowerSeries.C K).mapMatrix M ∧
      M.charpoly = S.residue.charpoly ∧
      min 1 (matrixPowerSeriesRadius Y) = min 1 (matrixPowerSeriesRadius S.reduction) := by
  let ev := evalMeromorphicAtGauss hs ht
  have hRestrict (f : TateDisk K 1) : ‖restrict hs f‖ = ‖f‖ := by
    change ‖restrict (show r ≤ 1 from hs) f‖ = ‖f‖
    apply (show ∀ (s : ℝ≥0) [Fact (0 < s)] (_ : s = 1) (h : s ≤ 1),
      ‖restrict h f‖ = ‖f‖ from fun s _ h hs => by
        subst s
        rw [restrict_self_eq, RingHom.id_apply]) r hr₁ hs
  have hEval (f : TateDisk K 1) : ‖ev (algebraMap (TateDisk K 1) (Meromorphic K 1) f)‖ = ‖f‖ :=
    (norm_evalMeromorphicAtGauss_algebraMap hs ht f).trans (hRestrict f)
  obtain ⟨U, L, hFactor, hUnit, hL, hLi⟩ :=
    exists_dworkChristolMatrixFactorization red hSurj hKernel π hπ₀ hπ hGap ev hEval
      (H : Matrix (Fin d) (Fin d) (Meromorphic K 1))
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp H.isUnit))
  let V := hUnit.unit
  have hV : (V : Matrix (Fin d) (Fin d) (Meromorphic K 1)) = L := hUnit.unit_spec
  have hVi : (↑V⁻¹ : Matrix (Fin d) (Fin d) (Meromorphic K 1)) = L⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hV]
    exact V.inv_mul
  obtain ⟨F, hF, hNorm⟩ := exists_analyticEuler_norm_bound_of_factorized_gauge hs ht
    S.coefficient B H V U (by rwa [hV]) hH hc hB (by simpa only [hV] using hL)
    (by simpa only [hVi] using hLi)
  obtain ⟨Y, M, hY₀, hY, hM, hR⟩ := exists_normalized_reduction_of_analytic_gauge
    S.coefficient F U S.reduction S.residue hF S.reduction_constant S.reduction_equation
  exact ⟨F, Y, M, fun i j => (hRestrict (F i j)) ▸ hNorm i j, hY₀, hY, hM, hR⟩

include hSurj hKernel hπ₀ hπ hGap in
/-- In the soluble case every normalized coefficient can be made integral
without changing the centered radius or the residue polynomial. -/
theorem exists_solubleTateEuler_normalized_integral_reduction {d : ℕ}
    (S : IntegralTateEulerSystem (K := K) p (d + 1))
    (hSoluble : unitDiskAnalyticEulerCappedRadius S.coefficient 0 = 1) :
    ∃ (F : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))
      (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⟦X⟧) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K),
      (∀ i j, ‖F i j‖ ≤ 1) ∧ (PowerSeries.constantCoeff K).mapMatrix Y = 1 ∧
      Y.map powerSeriesEuler = (taylor 1).mapMatrix F * Y - Y * (PowerSeries.C K).mapMatrix M ∧
      M.charpoly = S.residue.charpoly ∧
      min 1 (matrixPowerSeriesRadius Y) = min 1 (matrixPowerSeriesRadius S.reduction) := by
  let r := unitDiskGaussRadius 0
  let hr := unitDiskGaussRadius_pos 0
  letI : Fact (0 < r) := ⟨hr⟩
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  let hs := unitDiskGaussRadius_le_one 0
  obtain ⟨B, H, hH, hB⟩ := exists_solubleEuler_meromorphicGauge_bounded p S.coefficient hSoluble
  exact exists_normalized_bounded_reduction_of_meromorphic_gauge red hSurj hKernel π hπ₀ hπ hGap p
    hs (by simp [r, unitDiskGaussRadius]) ht S B H hH le_rfl hB

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] [CharZero E] [NormedAlgebra ℚ_[p] E] [IsBoundedSMul ℤ_[p] K]

/-- The canonical unit Gauss radius can be evaluated at any Gauss point of
norm one. -/
theorem unitDiskAnalyticEulerCappedRadius_eq_unitGauss {d : ℕ} {u : E}
    (hu : IsGaussPoint (K := K) 1 u) (G : Matrix (Fin d) (Fin d) (TateDisk K 1)) :
    unitDiskAnalyticEulerCappedRadius G 0 =
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu G)) := by
  letI : Fact (0 < unitDiskGaussRadius 0) := ⟨unitDiskGaussRadius_pos 0⟩
  have hGauss : IsGaussPoint (K := K) (unitDiskGaussRadius 0) u := by
    simpa [unitDiskGaussRadius] using hu
  rw [unitDiskAnalyticEulerCappedRadius_eq_at_gaussPoint 0 hGauss G]
  have hs : unitDiskGaussRadius 0 = 1 := by simp [unitDiskGaussRadius]
  rw [show (unitDiskGaussRadius 0 : ℝ≥0∞) = 1 by exact_mod_cast hs]
  have hAux (s : ℝ≥0) [Fact (0 < s)] (heq : s = 1) (hle : s ≤ 1)
      (hg : IsGaussPoint (K := K) s u) :
      localEulerFundamentalMatrix u ((restrictedTaylorAtGauss hle hg).mapMatrix G) =
        gaussPointEulerFundamentalMatrix hu G := by
    subst s
    rw [restrictedTaylorAtGauss, restrict_self_eq, RingHom.comp_id]
    rfl
  rw [hAux _ hs _ _]

include hSurj hKernel hπ₀ hπ hGap in
set_option maxHeartbeats 2300000 in
/-- A soluble analytical regular-singular system with rational p-integral
residue has full centered convergence radius. -/
theorem capped_reductionRadius_eq_one_of_soluble {d : ℕ}
    (S : IntegralTateEulerSystem (K := K) p (d + 1))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (hRat : S.HasRationalResidue p)
    (hSoluble : min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient)) = 1) :
    min 1 (matrixPowerSeriesRadius S.reduction) = 1 := by
  let ω : ℝ≥0∞ := padicFactorialRadius p
  let c := ω ^ ((d + 1) * (d + 1))
  have hω : 0 < ω := ENNReal.coe_pos.mpr (padicFactorialRadius_pos p)
  have hω₁ : ω ≤ 1 := by
    change (padicFactorialRadius p : ℝ≥0∞) ≤ 1
    exact_mod_cast (padicFactorialRadius_lt_one p).le
  apply capped_reductionRadius_eq_one_of_uniform_soluble_bound p S hζ ht hRat hSoluble
    (c := c) (ENNReal.pow_pos hω _)
  intro T u hu hTRat hT
  have hCanon : unitDiskAnalyticEulerCappedRadius T.coefficient 0 = 1 := by
    rwa [unitDiskAnalyticEulerCappedRadius_eq_unitGauss hu]
  obtain ⟨F, Y, M, hF, hY₀, hY, hM, hR⟩ :=
    exists_solubleTateEuler_normalized_integral_reduction red hSurj hKernel π hπ₀ hπ hGap p T hCanon
  have hBound := factorial_pow_le_matrixPowerSeriesRadius_of_integral_tateEuler p F Y M hF hY hY₀
    (hM.symm ▸ T.residue_splits) (hM.symm ▸ hTRat) (hM.symm ▸ T.residue_integral)
  rw [← hR]
  exact le_min (pow_le_one₀ hω.le hω₁) (by simpa only [c, ω, Fintype.card_fin] using hBound)

/-- Soluble regular-singular reductions over finite p-adic extensions have
full unit radius when the coefficient field contains a primitive pth root. -/
theorem capped_reductionRadius_eq_one_of_soluble_finiteDimensional
    [FiniteDimensional ℚ_[p] K] {d : ℕ} (S : IntegralTateEulerSystem (K := K) p (d + 1))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hRat : S.HasRationalResidue p)
    (hSoluble : unitDiskAnalyticEulerCappedRadius S.coefficient 0 = 1) :
    min 1 (matrixPowerSeriesRadius S.reduction) = 1 := by
  obtain ⟨π, hπ₀, hπ, hGap⟩ := exists_uniformizer_normGap_of_finiteDimensional_padic p (K := K)
  let hr : (0 : ℝ≥0) < 1 := Fact.out
  let F := CompletedGaussField K hr
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  letI : NormedAlgebra ℚ_[p] F := completedGaussPadicNormedAlgebra p hr
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  have h := (unitDiskAnalyticEulerCappedRadius_eq_unitGauss ht S.coefficient).symm.trans hSoluble
  exact capped_reductionRadius_eq_one_of_soluble (normResidueMap K)
    normResidueMap_surjective normResidueMap_eq_zero_iff π hπ₀ hπ hGap p S hζ ht hRat h

end EValuesFactorization
