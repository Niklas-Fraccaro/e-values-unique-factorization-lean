import EValuesFactorization.PadicResidueDigitBlocks
import EValuesFactorization.PadicResidueScaling
import EValuesFactorization.RegularSingularBasisChange
import EValuesFactorization.TateDiagonalShearRadius

/-! Iteratable Frobenius descent for a split p-integral regular-singular residue. -/

noncomputable section

open Polynomial StrictEUnit UniformSpace.Completion
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] K] {d : ℕ}

/-- Regular-singular analytic Euler data with split integral exponent lifts. -/
structure IntegralTateEulerSystem (d : ℕ) where
  coefficient : Matrix (Fin d) (Fin d) (TateDisk K 1)
  reduction : Matrix (Fin d) (Fin d) K⟦X⟧
  residue : Matrix (Fin d) (Fin d) K
  reduction_constant : (PowerSeries.constantCoeff K).mapMatrix reduction = 1
  reduction_equation : reduction.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix coefficient * reduction -
    reduction * (PowerSeries.C K).mapMatrix residue
  residue_splits : residue.charpoly.Splits (RingHom.id K)
  residue_integral : ∀ a ∈ residue.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a

namespace TateDisk

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] [CharZero E]

private theorem gaussPointEulerFundamentalMatrix_restrict_eq {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)]
    {t : E} (h : s = r) (hs : s ≤ r) (ht : IsGaussPoint (K := K) r t)
    (ht' : IsGaussPoint (K := K) s t) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    gaussPointEulerFundamentalMatrix ht' ((restrict hs).mapMatrix G) = gaussPointEulerFundamentalMatrix ht G := by
  subst s
  have hσ : restrict (K := K) hs = RingHom.id (TateDisk K r) := restrict_self_eq r
  rw [hσ]
  rfl

end TateDisk

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] [CharZero E] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
  [IsBoundedSMul ℤ_[p] K]

/-- The residue roots of a regular-singular system are rational. -/
def IntegralTateEulerSystem.HasRationalResidue (S : IntegralTateEulerSystem (K := K) p d) : Prop :=
  ∀ a ∈ S.residue.charpoly.roots, ∃ q : ℚ, (q : K) = a

set_option maxHeartbeats 2300000 in
/-- The first Frobenius step is valid for every split p-integral residue.
The output preserves rationality of the residue and has the integral lifts
needed for another step. -/
theorem exists_integralTateEulerSystem_frobenius_with_rational_residue
    (S : IntegralTateEulerSystem (K := K) p d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (ht' : IsGaussPoint (K := K) 1 (t ^ p))
    (hAbove : (padicFactorialRadius p : ℝ≥0∞) <
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) :
    ∃ S' : IntegralTateEulerSystem (K := K) p d,
      min 1 (matrixPowerSeriesRadius S'.reduction) = (min 1 (matrixPowerSeriesRadius S.reduction)) ^ p ∧
      (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht' S'.coefficient)) =
        (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) ^ p) ∧
      (S.HasRationalResidue p → S'.HasRationalResidue p) := by
  have hp : p.Prime := Fact.out
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  letI : Fact (0 < ((p : ℝ≥0)⁻¹)) := ⟨inv_pos.mpr (by exact_mod_cast hp.pos)⟩
  letI : Fact (0 < (1 : ℝ≥0) ^ p) := ⟨by simp⟩
  obtain ⟨U, k, _, hZero, hSplit, hRoots⟩ :=
    exists_padicResidue_digit_block_basis_with_root_provenance S.residue S.residue_splits S.residue_integral
  let M := (↑U⁻¹ : Matrix (Fin d) (Fin d) K) * S.residue * (U : Matrix (Fin d) (Fin d) K)
  let B := M - diagonalExponentShift k
  obtain ⟨G, Y, hY₀, hY, hOrd, hGen⟩ := TateDisk.exists_regularSingular_conjugation_preserves_radii ht
    S.coefficient S.reduction S.residue U S.reduction_equation S.reduction_constant
  obtain ⟨G₁, Y₁, hY₁₀, hY₁, hOrd₁, hGen₁⟩ :=
    TateDisk.exists_analyticEulerConnection_shift_residue_preserves_radii ht G Y M k hZero hY hY₀
  simp only [ENNReal.coe_one] at hOrd hGen hOrd₁ hGen₁
  have hA : (padicFactorialRadius p : ℝ≥0∞) < min 1 (matrixPowerSeriesRadius
      (gaussPointEulerFundamentalMatrix ht G₁)) := by
    rw [hGen₁, hGen]
    exact hAbove
  obtain ⟨H, D, hH, hD, hOR, hGR⟩ :=
    exists_analyticChristolConnection_generic_radius p ht G₁ hA hζ Y₁ B hSplit
      (fun a ha => (hRoots a ha).1) hY₁ hY₁₀
  let W := (TateDisk.taylor 1).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K 1)) * Y₁
  let Z := W.map (downsamplePowerSeries p)
  let B' := (p : K)⁻¹ • B
  let hs : (1 : ℝ≥0) ≤ (1 : ℝ≥0) ^ p := by simp
  let σ := TateDisk.restrict (K := K) hs
  let D' := σ.mapMatrix ((p : K)⁻¹ • D)
  have hW₀ : (PowerSeries.constantCoeff K).mapMatrix W = 1 := by
    change (PowerSeries.constantCoeff K).mapMatrix
      ((TateDisk.taylor 1).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K 1)) * Y₁) = 1
    have hHT :
        (PowerSeries.constantCoeff K).mapMatrix ((TateDisk.taylor 1).mapMatrix
          (H : Matrix (Fin d) (Fin d) (TateDisk K 1))) = (TateDisk.evalAtZero 1).mapMatrix
          (H : Matrix (Fin d) (Fin d) (TateDisk K 1)) := Matrix.ext fun i j =>
      TateDisk.constantCoeff_taylor 1 ((H : Matrix (Fin d) (Fin d) (TateDisk K 1)) i j)
    rw [map_mul, hHT, hH, hY₁₀, mul_one]
  have hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1 := by
    rw [← hW₀]
    ext i j : 1
    change PowerSeries.constantCoeff K (downsamplePowerSeries p (W i j)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_downsamplePowerSeries, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  have hDD : (TateDisk.taylor 1).mapMatrix D' = (p : K)⁻¹ • (TateDisk.taylor ((1 : ℝ≥0) ^ p)).mapMatrix D := by
    ext i j : 1
    change TateDisk.taylor 1 (σ ((p : K)⁻¹ • D i j)) = (p : K)⁻¹ • TateDisk.taylor ((1 : ℝ≥0) ^ p) (D i j)
    rw [TateDisk.taylor_restrict hs, Algebra.smul_def, map_mul, TateDisk.taylor_algebraMap, Algebra.smul_def]
    simp
  have hBB : (PowerSeries.C K).mapMatrix B' = (p : K)⁻¹ • (PowerSeries.C K).mapMatrix B := by
    ext i j : 1
    change PowerSeries.C K ((p : K)⁻¹ * B i j) = (p : K)⁻¹ • PowerSeries.C K (B i j)
    rw [map_mul, Algebra.smul_def]
    simp
  have hZ : Z.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix D' * Z -
      Z * (PowerSeries.C K).mapMatrix B' := by
    have h := congrArg (fun Q : Matrix (Fin d) (Fin d) K⟦X⟧ => (p : K)⁻¹ • Q) hD
    change (p : K)⁻¹ • ((TateDisk.taylor ((1 : ℝ≥0) ^ p)).mapMatrix D * Z) =
      (p : K)⁻¹ • ((p : K) • Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix B) at h
    rw [smul_add, smul_smul, inv_mul_cancel₀ hpK, one_smul,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← hDD, ← hBB] at h
    exact eq_sub_of_add_eq h.symm
  obtain ⟨hSplit', hRoots'⟩ := padicResidue_invPrime_splits_and_integral_with_root_provenance B hSplit
    (fun a ha => (hRoots a ha).2.1)
  let S' : IntegralTateEulerSystem (K := K) p d :=
    ⟨D', Z, B', hZ₀, hZ, hSplit', fun a ha => (hRoots' a ha).1⟩
  refine ⟨S', ?_, ?_, ?_⟩
  · change min 1 (matrixPowerSeriesRadius Z) = _
    rw [hOR, hOrd₁, hOrd]
  · change min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht' D')) = _
    rw [TateDisk.gaussPointEulerFundamentalMatrix_restrict_eq (one_pow p).symm hs (ht.pow hp.pos) ht',
      hGR, hGen₁, hGen]
  · intro hRat a ha
    have hpa : (p : K) * a ∈ B.charpoly.roots := (hRoots' a ha).2
    obtain ⟨b, hb, j, _, hj⟩ := (hRoots ((p : K) * a) hpa).2.2
    obtain ⟨q, hq⟩ := hRat b hb
    refine ⟨(q - (j : ℚ)) / (p : ℚ), ?_⟩
    push_cast
    apply (div_eq_iff hpK).mpr
    rw [hq, mul_comm, hj]

/-- One Frobenius step raises the two capped radii to the pth power while
retaining split p-integral exponents. -/
theorem exists_integralTateEulerSystem_frobenius
    (S : IntegralTateEulerSystem (K := K) p d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (ht' : IsGaussPoint (K := K) 1 (t ^ p))
    (hAbove : (padicFactorialRadius p : ℝ≥0∞) <
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) :
    ∃ S' : IntegralTateEulerSystem (K := K) p d,
      min 1 (matrixPowerSeriesRadius S'.reduction) = (min 1 (matrixPowerSeriesRadius S.reduction)) ^ p ∧
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht' S'.coefficient)) =
        (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) ^ p := by
  obtain ⟨S', hOrd, hGen, _⟩ :=
    exists_integralTateEulerSystem_frobenius_with_rational_residue p S hζ ht ht' hAbove
  exact ⟨S', hOrd, hGen⟩

end EValuesFactorization
