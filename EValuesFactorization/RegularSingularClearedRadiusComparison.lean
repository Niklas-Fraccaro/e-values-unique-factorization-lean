import EValuesFactorization.GenericRadiusBoundaryComparison
import EValuesFactorization.PadicInteriorScales
import EValuesFactorization.RegularSingularInteriorTate
import EValuesFactorization.RegularSingularRadiusRescale
import EValuesFactorization.TateEulerSystemBaseChange

/-! The ordinary and generic radius comparison for an actual cleared rational connection. -/

noncomputable section

open Filter Polynomial StrictEUnit EValuesFactorization.TateDisk
open scoped Topology NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra K F] [CharZero F]
  {r : ℝ≥0} [Fact (0 < r)] {t : E} {u : F} {d : ℕ}

/-- The unit-free same-disk version of independence from the Gauss target. -/
theorem capped_gaussPointEulerFundamentalMatrix_eq_of_targets
    (ht : IsGaussPoint (K := K) r t) (hu : IsGaussPoint (K := K) r u)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G)) =
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu G)) := by
  have h := analyticEulerGaussCappedRadius_eq_of_targets (le_refl r) ht hu G
  simpa only [restrictedTaylorAtGauss, restrict_self_eq, RingHom.comp_id, gaussPointEulerFundamentalMatrix] using h

variable [CharZero K] [Fact (0 < (1 : ℝ≥0))]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]

set_option maxHeartbeats 3200000 in
/-- The normalized formal reduction of a rational regular-singular system
with good clearing has logarithmic defect at most the cube of the rank
times the actual generic defect at the unit Gauss point. -/
theorem ordinaryRadius_pos_and_log_defect_le_of_cleared_integral_euler
    (T : K[X]) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1)
    (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⟦X⟧) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hInt : ∀ b ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = b)
    (hRat : ∀ b ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = b) :
    0 < min 1 (matrixPowerSeriesRadius Y) ∧ -Real.log (min 1 (matrixPowerSeriesRadius Y)).toReal ≤
      (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) *
        (-Real.log (gaussPointMatrixCappedRadius (T * X) U 0).toReal) := by
  have hp : p.Prime := Fact.out
  let x := padicInteriorLogRadius p
  apply ordinaryRadius_pos_and_log_defect_le_of_good_rational_clearing p T U hT₀ hT (matrixPowerSeriesRadius Y)
    (x := x) (tendsto_padicInteriorLogRadius_zero p)
    (Eventually.of_forall fun n => (padicInteriorLogRadius_neg hp n).le)
  apply Eventually.of_forall
  intro n
  let ρ := (Real.exp (x n)).toNNReal
  have hρ : 0 < ρ := Real.toNNReal_pos.mpr (Real.exp_pos _)
  letI : Fact (0 < ρ) := ⟨hρ⟩
  have hρ₁ : ρ < 1 := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_one]
    exact Real.exp_lt_one_iff.mpr (padicInteriorLogRadius_neg hp n)
  have hTNe : T ≠ 0 := fun h => by simp [h] at hT₀
  have hUnit := isUnit_ofPolynomial_of_unit_constant hρ₁ T hT₀ hT
  obtain ⟨G, hG⟩ := exists_clearedEulerMatrix_on_interior hρ₁ T U hT₀ hT
  have hEquation := powerSeriesEuler_eq_of_cleared_interior T U G hUnit hG Y M hY
  let L := PrimitiveAndPowerRootExtension K p (p : K) (n + 1)
  letI := finitePadicExtensionNormedField (K := K) (L := L) p
  letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  letI := finitePadicExtension_isUltrametricDist (K := K) (L := L) p
  letI := finitePadicExtension_complete (K := K) (L := L) p
  letI := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L) p
  letI := finitePadicExtension_finiteDimensional (K := K) (L := L) p
  letI := finitePadicExtensionPadicIntAlgebra (K := K) (L := L) p
  letI := finitePadicExtension_padicIntScalarTower (K := K) (L := L) p
  letI := finitePadicExtension_padicIntBoundedSMul (K := K) (L := L) p
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨ζ, a, hζ, ha⟩ := exists_isPrimitiveRoot_and_pow_eq_primitiveAndPowerRootExtension K
    hp.pos (p : K) (Nat.succ_pos n)
  have hScale : ‖(a : L)‖₊ = ρ := nnnorm_eq_padicInteriorRadius_of_pow_eq_prime p
    (by simpa only [map_natCast] using ha)
  have ha₀ : (a : L) ≠ 0 := nnnorm_ne_zero_iff.mp (hScale.trans_ne hρ.ne')
  let G' := (TateDisk.mapCoefficients (L := L) ρ).mapMatrix G
  let Y' := (PowerSeries.map (algebraMap K L)).mapMatrix Y
  let M' := (algebraMap K L).mapMatrix M
  obtain ⟨hY₀', hEquation', hSplit', hInt', hRat'⟩ :=
    normalized_integral_rational_euler_reduction_mapCoefficients (L := L) p ρ G Y M
      hEquation hY₀ hSplit hInt hRat
  let C := CompletedGaussField L hρ
  letI : CharZero C := charZero_of_injective_algebraMap (algebraMap L C).injective
  letI : Algebra K C := ((algebraMap L C).comp (algebraMap K L)).toAlgebra
  have hMap : algebraMap K C = (algebraMap L C).comp (algebraMap K L) := rfl
  let ht := CompletedGaussField.isGaussPoint (K := L) hρ
  let htK := ht.restrict_coefficients_of_algebraMap_eq hMap
  let ht₀ := CompletedGaussField.isGaussPoint (K := K) hρ
  letI : CharZero (CompletedGaussField K hρ) :=
    charZero_of_injective_algebraMap (algebraMap K (CompletedGaussField K hρ)).injective
  have hBound := normalized_genericRadius_pow_le_normalized_reductionRadius p ha₀ hScale hζ ht
    G' Y' M' hY₀' hEquation' hSplit' hRat' hInt'
  have hGeneric : min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G')) =
      gaussPointMatrixCappedRadius (T * X) U (x n) := by
    rw [capped_gaussEulerRadius_mapCoefficients_of_algebraMap_eq hMap ht G,
      capped_gaussPointEulerFundamentalMatrix_eq_of_targets htK ht₀ G,
      gaussPointEulerFundamentalMatrix_eq_cleared_rational T hTNe U G hUnit hG]
    rfl
  have hOr : matrixPowerSeriesRadius Y' = matrixPowerSeriesRadius Y :=
    matrixPowerSeriesRadius_map_algebraMap Y
  change ((min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G'))) /
    (ρ : ℝ≥0∞)) ^ _ ≤ min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius Y') / (ρ : ℝ≥0∞) at hBound
  rwa [hGeneric, hOr] at hBound

end EValuesFactorization
