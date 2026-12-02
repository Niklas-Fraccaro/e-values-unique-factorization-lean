import EValuesFactorization.TateFractionCyclicVector
import EValuesFactorization.TateDiskRestriction

/-! Gauss-point Taylor expansion of meromorphic functions on a closed Tate disk. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E}

/-- Restriction followed by formal Taylor expansion at a Gauss point. -/
def restrictedTaylorAtGauss (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t) :
    TateDisk K r →+* E⟦X⟧ :=
  ((taylor s).comp (translateToGaussPoint ht)).comp (restrict hsr)

theorem restrict_injective (hsr : s ≤ r) : Function.Injective (restrict (K := K) hsr) := by
  intro f g h
  apply taylor_injective r
  rw [← taylor_restrict hsr f, ← taylor_restrict hsr g, h]

omit [CompleteSpace K] in
theorem norm_constantCoeff_restrictedTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : TateDisk K r) :
    ‖PowerSeries.constantCoeff E (restrictedTaylorAtGauss hsr ht f)‖ = ‖restrict hsr f‖ := by
  change ‖evalGaussPoint ht (restrict hsr f)‖ = ‖restrict hsr f‖
  exact norm_evalGaussPoint ht (restrict hsr f)

theorem constantCoeff_restrictedTaylorAtGauss_ne_zero (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) {f : TateDisk K r} (hf : f ≠ 0) :
    PowerSeries.constantCoeff E (restrictedTaylorAtGauss hsr ht f) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_constantCoeff_restrictedTaylorAtGauss hsr ht f]
  exact norm_pos_iff.mpr fun h => hf (restrict_injective hsr (h.trans (map_zero _).symm))

omit [CompleteSpace K] in
/-- At the Gauss center, the constant term dominates the coefficients of
the restricted weighted Taylor expansion. -/
theorem weighted_coeff_restrictedTaylorAtGauss_le_constantCoeff (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : TateDisk K r) (n : ℕ) :
    ‖PowerSeries.coeff E n (restrictedTaylorAtGauss hsr ht f)‖₊ * s ^ n ≤
      ‖PowerSeries.constantCoeff E (restrictedTaylorAtGauss hsr ht f)‖₊ := by
  let g : TateDisk K s := restrict hsr f
  let σ : TateDisk K s →+* TateDisk E s := translateToGaussPoint ht
  have hNorm : ‖σ g‖ = ‖g‖ := by
    have h := (isometry_translateToGaussPoint ht).dist_eq g 0
    change dist (σ g) (σ 0) = dist g 0 at h
    simpa only [map_zero, dist_zero_right] using h
  have h := weighted_taylor_coeff_le s (σ g) n
  rw [hNorm, ← norm_constantCoeff_restrictedTaylorAtGauss hsr ht f] at h
  exact_mod_cast h

omit [CompleteSpace K] in
theorem le_powerSeriesRadius_restrictedTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : TateDisk K r) :
    (s : ℝ≥0∞) ≤ powerSeriesRadius (restrictedTaylorAtGauss hsr ht f) :=
  le_powerSeriesRadius_taylor_translateToGaussPoint ht (restrict hsr f)

theorem le_powerSeriesRadius_inv_restrictedTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) {f : TateDisk K r} (hf : f ≠ 0) :
    (s : ℝ≥0∞) ≤ powerSeriesRadius (restrictedTaylorAtGauss hsr ht f)⁻¹ :=
  le_powerSeriesRadius_inv_of_dominantConstant _ s
    (constantCoeff_restrictedTaylorAtGauss_ne_zero hsr ht hf)
    (weighted_coeff_restrictedTaylorAtGauss_le_constantCoeff hsr ht f)

private theorem isUnit_restrictedTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) {f : TateDisk K r} (hf : f ≠ 0) :
    IsUnit (restrictedTaylorAtGauss hsr ht f) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (constantCoeff_restrictedTaylorAtGauss_ne_zero hsr ht hf))

/-- Every nonzero denominator is a unit after Gauss-point expansion, so
the Taylor map extends to the meromorphic function field. -/
def meromorphicTaylorAtGauss (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t) :
    Meromorphic K r →+* E⟦X⟧ :=
  IsLocalization.lift (M := nonZeroDivisors (TateDisk K r)) (g := restrictedTaylorAtGauss hsr ht)
    (fun f => isUnit_restrictedTaylorAtGauss hsr ht (nonZeroDivisors.ne_zero f.property))

@[simp] theorem meromorphicTaylorAtGauss_algebraMap (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : TateDisk K r) :
    meromorphicTaylorAtGauss hsr ht (algebraMap (TateDisk K r) (Meromorphic K r) f) =
      restrictedTaylorAtGauss hsr ht f := IsLocalization.lift_eq _ f

theorem meromorphicTaylorAtGauss_div (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (P Q : TateDisk K r) (hQ : Q ≠ 0) :
    meromorphicTaylorAtGauss hsr ht
      (algebraMap (TateDisk K r) (Meromorphic K r) P / algebraMap (TateDisk K r) (Meromorphic K r) Q) =
      restrictedTaylorAtGauss hsr ht P * (restrictedTaylorAtGauss hsr ht Q)⁻¹ := by
  let ι := algebraMap (TateDisk K r) (Meromorphic K r)
  let τ := restrictedTaylorAtGauss hsr ht
  let φ := meromorphicTaylorAtGauss hsr ht
  have hι : ι Q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hQ)
  have hQτ : PowerSeries.constantCoeff E (τ Q) ≠ 0 :=
    constantCoeff_restrictedTaylorAtGauss_ne_zero hsr ht hQ
  have h₁ : φ (ι P / ι Q) * τ Q = τ P := by
    rw [← meromorphicTaylorAtGauss_algebraMap hsr ht Q, ← map_mul, div_mul_cancel₀ _ hι,
      meromorphicTaylorAtGauss_algebraMap hsr ht P]
  have h₂ : (τ P * (τ Q)⁻¹) * τ Q = τ P := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hQτ, mul_one]
  exact (isUnit_restrictedTaylorAtGauss hsr ht hQ).mul_right_cancel (h₁.trans h₂.symm)

/-- Every meromorphic function has Taylor radius at least the Gauss radius
at the Gauss center. -/
theorem le_powerSeriesRadius_meromorphicTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : Meromorphic K r) :
    (s : ℝ≥0∞) ≤ powerSeriesRadius (meromorphicTaylorAtGauss hsr ht f) := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk K r) f
  have hQ₀ := nonZeroDivisors.ne_zero hQ
  rw [meromorphicTaylorAtGauss_div hsr ht P Q hQ₀]
  exact (le_min (le_powerSeriesRadius_restrictedTaylorAtGauss hsr ht P)
    (le_powerSeriesRadius_inv_restrictedTaylorAtGauss hsr ht hQ₀)).trans
      (min_le_powerSeriesRadius_mul _ _)

theorem le_matrixPowerSeriesRadius_meromorphicTaylorAtGauss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t) (M : Matrix ι ι (Meromorphic K r)) :
    (s : ℝ≥0∞) ≤ matrixPowerSeriesRadius ((meromorphicTaylorAtGauss hsr ht).mapMatrix M) := by
  refine le_iInf fun i => le_iInf fun j => ?_
  exact le_powerSeriesRadius_meromorphicTaylorAtGauss hsr ht (M i j)

omit [CompleteSpace K] in
theorem derivative_restrictedTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : TateDisk K r) :
    PowerSeries.derivative E (restrictedTaylorAtGauss hsr ht f) =
      restrictedTaylorAtGauss hsr ht (derivative f) := by
  change PowerSeries.derivative E (taylor s (translateToGaussPoint ht (restrict hsr f))) =
    taylor s (translateToGaussPoint ht (restrict hsr (derivative f)))
  rw [← taylor_derivative, ← translateToGaussPoint_derivative, ← restrict_derivative]

/-- The extended meromorphic Taylor map commutes with the ordinary derivative. -/
theorem derivative_meromorphicTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (f : Meromorphic K r) :
    PowerSeries.derivative E (meromorphicTaylorAtGauss hsr ht f) =
      meromorphicTaylorAtGauss hsr ht (meromorphicDerivation f) := by
  let ι := algebraMap (TateDisk K r) (Meromorphic K r)
  let φ := meromorphicTaylorAtGauss hsr ht
  let d : Derivation K (Meromorphic K r) (Meromorphic K r) := meromorphicDerivation
  let D := PowerSeries.derivative E
  have hBase (P : TateDisk K r) : D (φ (ι P)) = φ (d (ι P)) := by
    change PowerSeries.derivative E (meromorphicTaylorAtGauss hsr ht
      (algebraMap (TateDisk K r) (Meromorphic K r) P)) = meromorphicTaylorAtGauss hsr ht
        (meromorphicDerivation (algebraMap (TateDisk K r) (Meromorphic K r) P))
    rw [meromorphicDerivation_algebraMap, meromorphicTaylorAtGauss_algebraMap,
      meromorphicTaylorAtGauss_algebraMap, derivative_restrictedTaylorAtGauss]
  obtain ⟨P, Q, hQ, hf⟩ := IsFractionRing.div_surjective (A := TateDisk K r) f
  have hQ₀ : ι Q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hQUnit : IsUnit (φ (ι Q)) := (isUnit_iff_ne_zero.mpr hQ₀).map φ
  have hProd : ι Q * f = ι P := by rw [← hf, mul_comm (ι Q), div_mul_cancel₀ _ hQ₀]
  have hProdφ : φ (ι Q) * φ f = φ (ι P) := by rw [← map_mul, hProd]
  have hDeriv₁ : φ (d (ι P)) = φ (ι Q) * φ (d f) + φ f * φ (d (ι Q)) := by
    rw [← hProd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, φ.map_add, φ.map_mul, φ.map_mul]
  have hDeriv₂ : φ (d (ι P)) = φ (ι Q) * D (φ f) + φ f * φ (d (ι Q)) := by
    rw [← hBase, ← hProdφ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hBase]
  exact hQUnit.mul_left_cancel (add_right_cancel (hDeriv₂.symm.trans hDeriv₁))

end EValuesFactorization.TateDisk
