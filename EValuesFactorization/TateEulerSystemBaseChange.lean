import EValuesFactorization.ChristolIntegralStep
import EValuesFactorization.TateDiskBaseChange
import EValuesFactorization.TateGaussRadiusTarget

/-! Isometric changes of coefficients preserve both regular-singular radii. -/

noncomputable section

open Polynomial StrictEUnit
open scoped PowerSeries NNReal ENNReal

namespace EValuesFactorization

open TateDisk

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L]

theorem powerSeriesRadius_map_algebraMap (f : K⟦X⟧) :
    powerSeriesRadius (PowerSeries.map (algebraMap K L) f) = powerSeriesRadius f := by
  change (FormalMultilinearSeries.ofScalars L (fun n => PowerSeries.coeff L n
    (PowerSeries.map (algebraMap K L) f))).radius =
      (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)).radius
  unfold FormalMultilinearSeries.radius
  simp only [FormalMultilinearSeries.ofScalars_norm, PowerSeries.coeff_map, norm_algebraMap']

theorem matrixPowerSeriesRadius_map_algebraMap {ι : Type*} (Y : Matrix ι ι K⟦X⟧) :
    matrixPowerSeriesRadius (Y.map (PowerSeries.map (algebraMap K L))) =
      matrixPowerSeriesRadius Y := by
  simp only [matrixPowerSeriesRadius, Matrix.map_apply, powerSeriesRadius_map_algebraMap]

private theorem map_powerSeriesEuler (f : K⟦X⟧) :
    PowerSeries.map (algebraMap K L) (powerSeriesEuler f) =
      powerSeriesEuler (PowerSeries.map (algebraMap K L) f) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, coeff_powerSeriesEuler, map_mul, map_natCast]

private theorem constCoeff_map_algebraMap (f : K⟦X⟧) :
    PowerSeries.constantCoeff L (PowerSeries.map (algebraMap K L) f) =
      algebraMap K L (PowerSeries.constantCoeff K f) := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

variable [IsUltrametricDist K] [IsUltrametricDist L] [CompleteSpace K] [CompleteSpace L]
  {d : ℕ}

section GaussPoint

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] [Algebra L E]
  {r : ℝ≥0} [Fact (0 < r)] {t : E}

omit [CompleteSpace K] [CompleteSpace L] in
/-- In a common Gauss target, scalar extension gives exactly the same formal
fundamental matrix at any positive disk radius. -/
theorem gaussPointEulerFundamentalMatrix_mapCoefficients_of_algebraMap_eq
    (hMap : algebraMap K E = (algebraMap L E).comp (algebraMap K L))
    (ht : IsGaussPoint (K := L) r t) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    gaussPointEulerFundamentalMatrix ht ((TateDisk.mapCoefficients (L := L) r).mapMatrix G) =
      gaussPointEulerFundamentalMatrix (ht.restrict_coefficients_of_algebraMap_eq hMap) G := by
  unfold gaussPointEulerFundamentalMatrix
  apply congrArg (localEulerFundamentalMatrix t)
  ext i j : 1
  exact taylor_translateToGaussPoint_mapCoefficients_of_algebraMap_eq hMap ht (G i j)

omit [CompleteSpace K] [CompleteSpace L] in
/-- Capping at any positive disk radius commutes with the isometric
coefficient extension. -/
theorem capped_gaussEulerRadius_mapCoefficients_of_algebraMap_eq
    (hMap : algebraMap K E = (algebraMap L E).comp (algebraMap K L))
    (ht : IsGaussPoint (K := L) r t) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      (gaussPointEulerFundamentalMatrix ht ((TateDisk.mapCoefficients (L := L) r).mapMatrix G))) =
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      (gaussPointEulerFundamentalMatrix (ht.restrict_coefficients_of_algebraMap_eq hMap) G)) := by
  rw [gaussPointEulerFundamentalMatrix_mapCoefficients_of_algebraMap_eq hMap]

omit [CompleteSpace K] [CompleteSpace L] in
theorem capped_gaussEulerRadius_mapCoefficients [IsScalarTower K L E]
    (ht : IsGaussPoint (K := L) r t) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      (gaussPointEulerFundamentalMatrix ht ((TateDisk.mapCoefficients (L := L) r).mapMatrix G))) =
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      (gaussPointEulerFundamentalMatrix (ht.restrict_coefficients (K := K)) G)) :=
  capped_gaussEulerRadius_mapCoefficients_of_algebraMap_eq (IsScalarTower.algebraMap_eq K L E) ht G

end GaussPoint

set_option maxHeartbeats 1500000 in
/-- Scalar extension leaves the entire capped Gauss-radius curve unchanged. -/
theorem unitDiskAnalyticEulerCappedRadius_mapCoefficients [CharZero K] [CharZero L]
    [Fact (0 < (1 : ℝ≥0))]
    (G : Matrix (Fin d) (Fin d) (TateDisk K 1)) (x : ℝ) :
    unitDiskAnalyticEulerCappedRadius ((TateDisk.mapCoefficients (L := L) 1).mapMatrix G) x =
      unitDiskAnalyticEulerCappedRadius G x := by
  let s := unitDiskGaussRadius x
  let hr : 0 < s := unitDiskGaussRadius_pos x
  letI : Fact (0 < s) := ⟨hr⟩
  let E := CompletedGaussField L hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  letI : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have hMap : algebraMap K E = (algebraMap L E).comp (algebraMap K L) := rfl
  let t := CompletedGaussField.point (K := L) hr
  let ht : IsGaussPoint (K := L) s t := CompletedGaussField.isGaussPoint (K := L) hr
  let htK : IsGaussPoint (K := K) s t := ht.restrict_coefficients_of_algebraMap_eq hMap
  let hs := unitDiskGaussRadius_le_one x
  have hG : (restrictedTaylorAtGauss hs ht).mapMatrix
      ((TateDisk.mapCoefficients (L := L) 1).mapMatrix G) =
        (restrictedTaylorAtGauss hs htK).mapMatrix G := by
    ext i j : 1
    change taylor s (translateToGaussPoint ht
      (restrict hs (TateDisk.mapCoefficients (K := K) (L := L) 1 (G i j)))) =
        taylor s (translateToGaussPoint htK (restrict hs (G i j)))
    rw [← TateDisk.mapCoefficients_restrict 1 hs (G i j)]
    exact taylor_translateToGaussPoint_mapCoefficients_of_algebraMap_eq hMap ht (restrict hs (G i j))
  rw [unitDiskAnalyticEulerCappedRadius_eq_at_gaussPoint x ht,
    unitDiskAnalyticEulerCappedRadius_eq_at_gaussPoint x htK, hG]

omit [IsUltrametricDist K] [IsUltrametricDist L] [CompleteSpace K] [CompleteSpace L] in
private theorem exists_original_charpoly_root (M : Matrix (Fin d) (Fin d) K)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    {a : L} (ha : a ∈ ((algebraMap K L).mapMatrix M).charpoly.roots) :
    ∃ b ∈ M.charpoly.roots, algebraMap K L b = a := by
  change a ∈ (M.map (algebraMap K L)).charpoly.roots at ha
  rw [Matrix.charpoly_map, Polynomial.roots_map (algebraMap K L) hSplit] at ha
  exact Multiset.mem_map.mp ha

set_option maxHeartbeats 1500000 in
/-- The mapped ordinary reduction is normalized and solves the extended
Euler equation at any positive Tate radius. -/
theorem normalized_euler_reduction_mapCoefficients (r : ℝ≥0) [Fact (0 < r)]
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (M : Matrix (Fin d) (Fin d) K)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    let G' := (TateDisk.mapCoefficients (L := L) r).mapMatrix G
    let Y' := (PowerSeries.map (algebraMap K L)).mapMatrix Y
    let M' := (algebraMap K L).mapMatrix M
    (PowerSeries.constantCoeff L).mapMatrix Y' = 1 ∧
      Y'.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G' * Y' - Y' * (PowerSeries.C L).mapMatrix M' := by
  let F : Matrix (Fin d) (Fin d) K⟦X⟧ →+* Matrix (Fin d) (Fin d) L⟦X⟧ :=
    (PowerSeries.map (algebraMap K L)).mapMatrix
  let G' := (TateDisk.mapCoefficients (L := L) r).mapMatrix G
  let M' := (algebraMap K L).mapMatrix M
  have hConst : (PowerSeries.constantCoeff L).mapMatrix (F Y) =
      (algebraMap K L).mapMatrix ((PowerSeries.constantCoeff K).mapMatrix Y) :=
    Matrix.ext fun i j => constCoeff_map_algebraMap (Y i j)
  have hEuler : F (Y.map powerSeriesEuler) = (F Y).map powerSeriesEuler :=
    Matrix.ext fun i j => map_powerSeriesEuler (Y i j)
  have hTaylor : F ((TateDisk.taylor r).mapMatrix G) = (TateDisk.taylor r).mapMatrix G' := by
    ext i j : 1
    change PowerSeries.map (algebraMap K L) (TateDisk.taylor r (G i j)) =
      TateDisk.taylor r (TateDisk.mapCoefficients (K := K) (L := L) r (G i j))
    exact (taylor_mapCoefficients (K := K) (L := L) r (G i j)).symm
  have hC : F ((PowerSeries.C K).mapMatrix M) = (PowerSeries.C L).mapMatrix M' :=
    Matrix.ext fun i j => PowerSeries.map_C (algebraMap K L) (M i j)
  refine ⟨?_, ?_⟩
  · change (PowerSeries.constantCoeff L).mapMatrix (F Y) = 1
    rw [hConst, hY₀, map_one]
  · have h := congrArg F hY
    rw [hEuler, map_sub, map_mul, map_mul, hTaylor, hC] at h
    exact h

variable (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] K] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] K L]

omit [IsUltrametricDist K] [IsUltrametricDist L] [CompleteSpace K] [CompleteSpace L] in
private theorem split_integral_residue_map_algebraMap
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hInt : ∀ a ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a) :
    let M' := (algebraMap K L).mapMatrix M
    M'.charpoly.Splits (RingHom.id L) ∧
      ∀ a ∈ M'.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] L z = a := by
  constructor
  · change (M.map (algebraMap K L)).charpoly.Splits (RingHom.id L)
    rw [Matrix.charpoly_map, Polynomial.splits_id_iff_splits]
    exact Polynomial.splits_of_splits_id (algebraMap K L) hSplit
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_original_charpoly_root M hSplit ha
    obtain ⟨z, hz⟩ := hInt b hb
    refine ⟨z, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℤ_[p] K L, hz, hab]

omit [IsUltrametricDist K] [IsUltrametricDist L] [CompleteSpace K] [CompleteSpace L] in
private theorem rational_residue_map_algebraMap [CharZero K] [CharZero L]
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∀ a ∈ ((algebraMap K L).mapMatrix M).charpoly.roots, ∃ q : ℚ, (q : L) = a := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := exists_original_charpoly_root M hSplit ha
  obtain ⟨q, hq⟩ := hRat b hb
  exact ⟨q, by rw [← map_ratCast (algebraMap K L), hq, hab]⟩

set_option maxHeartbeats 1500000 in
/-- Scalar extension carries the normalized equation and all split rational
p-integral residue data on a closed disk of arbitrary positive radius. -/
theorem normalized_integral_rational_euler_reduction_mapCoefficients [CharZero K] [CharZero L]
    (r : ℝ≥0) [Fact (0 < r)]
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (M : Matrix (Fin d) (Fin d) K)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hInt : ∀ a ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a)
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    let G' := (TateDisk.mapCoefficients (L := L) r).mapMatrix G
    let Y' := (PowerSeries.map (algebraMap K L)).mapMatrix Y
    let M' := (algebraMap K L).mapMatrix M
    (PowerSeries.constantCoeff L).mapMatrix Y' = 1 ∧
      Y'.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G' * Y' - Y' * (PowerSeries.C L).mapMatrix M' ∧
      M'.charpoly.Splits (RingHom.id L) ∧
      (∀ a ∈ M'.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] L z = a) ∧
      (∀ a ∈ M'.charpoly.roots, ∃ q : ℚ, (q : L) = a) := by
  obtain ⟨hY₀', hY'⟩ := normalized_euler_reduction_mapCoefficients (L := L) r G Y M hY hY₀
  obtain ⟨hSplit', hInt'⟩ := split_integral_residue_map_algebraMap (L := L) p M hSplit hInt
  exact ⟨hY₀', hY', hSplit', hInt', rational_residue_map_algebraMap M hSplit hRat⟩

variable [Fact (0 < (1 : ℝ≥0))]

set_option maxHeartbeats 1500000 in
/-- Carry a normalized system and its residue lifts along an isometric
coefficient field extension. -/
def IntegralTateEulerSystem.baseChange (S : IntegralTateEulerSystem (K := K) p d) :
    IntegralTateEulerSystem (K := L) p d where
  coefficient := (TateDisk.mapCoefficients (L := L) 1).mapMatrix S.coefficient
  reduction := (PowerSeries.map (algebraMap K L)).mapMatrix S.reduction
  residue := (algebraMap K L).mapMatrix S.residue
  reduction_constant := (normalized_euler_reduction_mapCoefficients (L := L)
    1 S.coefficient S.reduction S.residue S.reduction_equation S.reduction_constant).1
  reduction_equation := (normalized_euler_reduction_mapCoefficients (L := L)
    1 S.coefficient S.reduction S.residue S.reduction_equation S.reduction_constant).2
  residue_splits := (split_integral_residue_map_algebraMap (L := L) p S.residue S.residue_splits
    S.residue_integral).1
  residue_integral := (split_integral_residue_map_algebraMap (L := L) p S.residue S.residue_splits
    S.residue_integral).2

theorem IntegralTateEulerSystem.HasRationalResidue.baseChange [CharZero K] [CharZero L]
    {S : IntegralTateEulerSystem (K := K) p d} (hS : S.HasRationalResidue p) :
    (S.baseChange (L := L) p).HasRationalResidue p :=
  rational_residue_map_algebraMap S.residue S.residue_splits hS

theorem IntegralTateEulerSystem.matrixPowerSeriesRadius_baseChange
    (S : IntegralTateEulerSystem (K := K) p d) :
    matrixPowerSeriesRadius (S.baseChange (L := L) p).reduction =
      matrixPowerSeriesRadius S.reduction :=
  matrixPowerSeriesRadius_map_algebraMap S.reduction

theorem IntegralTateEulerSystem.unitDiskAnalyticEulerCappedRadius_baseChange [CharZero K] [CharZero L]
    (S : IntegralTateEulerSystem (K := K) p d) (x : ℝ) :
    unitDiskAnalyticEulerCappedRadius (S.baseChange (L := L) p).coefficient x =
      unitDiskAnalyticEulerCappedRadius S.coefficient x :=
  unitDiskAnalyticEulerCappedRadius_mapCoefficients S.coefficient x

end EValuesFactorization
