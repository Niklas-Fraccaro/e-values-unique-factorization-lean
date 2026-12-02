import EValuesFactorization.ChristolAnalyticDescent
import EValuesFactorization.ChristolFactorialThreshold
import EValuesFactorization.ChristolGaussGauge
import EValuesFactorization.GaussEulerFallingRadius
import EValuesFactorization.PowerSeriesRadiusRescale

/-! Analytic Frobenius descent with both ordinary and generic radius identities. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

private theorem nnnorm_primitiveRoot_eq_one {L : Type*} [NormedField L] {a : L} {p : ℕ}
    (hp : p ≠ 0) (h : IsPrimitiveRoot a p) : ‖a‖₊ = 1 := by
  apply NNReal.eq
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp).mp (by
    rw [← norm_pow, h.pow_eq_one, norm_one, one_pow])

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

/-- The pinned Taylor solution at a Gauss point for an analytic Euler matrix. -/
def gaussPointEulerFundamentalMatrix {r : ℝ≥0} [Fact (0 < r)] {t : E}
    (ht : IsGaussPoint (K := K) r t) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    Matrix (Fin d) (Fin d) E⟦X⟧ :=
  localEulerFundamentalMatrix t (((TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)).mapMatrix G)

set_option maxHeartbeats 2100000 in
/-- The Frobenius descendant on an arbitrary disk retains the rotation
covariance and the pullback equation needed for all smaller disks. -/
theorem exists_analyticChristolConnection_with_gauss_covariance
    {ρ : ℝ≥0} [Fact (0 < ρ)]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    [Fact (0 < ρ ^ p)]
    {t : E} (ht : IsGaussPoint (K := K) ρ t)
    (G : Matrix (Fin d) (Fin d) (TateDisk K ρ))
    (hAbove : ((padicFactorialRadius p * ρ : ℝ≥0) : ℝ≥0∞) <
      min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G)))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor ρ).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    ∃ (H : (Matrix (Fin d) (Fin d) (TateDisk K ρ))ˣ)
      (D : Matrix (Fin d) (Fin d) (TateDisk K (ρ ^ p))),
      (TateDisk.evalAtZero ρ).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K ρ)) = 1 ∧
      let Z := ((TateDisk.taylor ρ).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K ρ)) * Y).map
        (downsamplePowerSeries p)
      let hp : p.Prime := Fact.out
      (TateDisk.taylor (ρ ^ p)).mapMatrix D * Z =
        (p : K) • Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M ∧
      min ((ρ : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius Z) = (min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p ∧
      min ((ρ : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius
          (gaussPointEulerFundamentalMatrix (ht.pow hp.pos) ((p : K)⁻¹ • D))) =
        (min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G))) ^ p ∧
      (∀ i j, Summable fun n =>
        ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j) ∧
      (∀ hu : ‖ζ‖₊ = 1, (TateDisk.rotate hu).mapMatrix
        (H : Matrix (Fin d) (Fin d) (TateDisk K ρ)) *
          christolRotationMatrix ζ (TateDisk.eulerFallingConnection G) = H) ∧
      (TateDisk.expand K ρ p hp.pos).mapMatrix D * (H : Matrix (Fin d) (Fin d) (TateDisk K ρ)) =
        (H : Matrix (Fin d) (Fin d) (TateDisk K ρ)).map TateDisk.euler +
          (H : Matrix (Fin d) (Fin d) (TateDisk K ρ)) * G := by
  have hp : p.Prime := Fact.out
  let ω := padicFactorialRadius p
  have hρ : 0 < ρ := Fact.out
  letI : Fact (0 < ω * ρ) := ⟨mul_pos (padicFactorialRadius_pos p) hρ⟩
  let F := gaussPointEulerFundamentalMatrix ht G
  let f := TateDisk.evalGaussPoint ht
  have ht₀ : t ≠ 0 := by
    intro h
    have hn := ht.nnnorm_eq
    rw [h, nnnorm_zero] at hn
    exact hρ.ne' hn.symm
  have hF : (PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative F =
      ((TateDisk.taylor ρ).comp (TateDisk.translateToGaussPoint ht)).mapMatrix G * F :=
    localEulerFundamentalMatrix_equation ht₀ _
  have hF₀ : (PowerSeries.constantCoeff E).mapMatrix F = 1 := localEulerFundamentalMatrix_constantCoeff _ _
  have hCoefficient (n : ℕ) (i j : Fin d) :
      f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E) =
        t ^ n * PowerSeries.coeff E n (F i j) :=
    TateDisk.evalGaussPoint_eulerFallingConnection (ω * ρ) ht
      (mul_le_of_le_one_left (zero_le _) (padicFactorialRadius_lt_one p).le) G F
      (hAbove.trans_le (min_le_right _ _)) hF hF₀ n i j
  have hRadius (i j : Fin d) :
      (ω : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
        (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius := by
    have hEqual : (FormalMultilinearSeries.ofScalars E
        (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius =
          powerSeriesRadius (PowerSeries.rescale t (F i j)) := by
      change (FormalMultilinearSeries.ofScalars E
        (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius =
          (FormalMultilinearSeries.ofScalars E
            (fun n => PowerSeries.coeff E n (PowerSeries.rescale t (F i j)))).radius
      simp only [hCoefficient, PowerSeries.coeff_rescale, mul_comm (t ^ _)]
    rw [hEqual, powerSeriesRadius_rescale ht₀, ht.nnnorm_eq]
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr hρ.ne'))
      (Or.inl ENNReal.coe_ne_top)).mpr
    rw [← ENNReal.coe_mul]
    exact hAbove.trans_le ((min_le_right _ _).trans (matrixPowerSeriesRadius_le_entry F i j))
  have hIso := TateDisk.isometry_evalGaussPoint ht
  obtain ⟨H, hH, hCov, D, hEquation, _, hOrd, hPullback⟩ :=
    exists_analyticChristolConnection_with_covariance p f hIso G hRadius hζ Y M hSplit hRoots hY hY₀
  have hζE : IsPrimitiveRoot (algebraMap K E ζ) p :=
    hζ.map_of_injective (algebraMap K E).injective
  have hSummable (i j : Fin d) :
      Summable fun n => ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j := by
    simpa only [pow_one] using summable_christol_shifted_terms_of_radius_gt_factorialRadius p f hIso
      (fun n => TateDisk.eulerFallingConnection G n i j) (hRadius i j) ζ hζ 1 hp.one_lt
  have hDistance : ‖(algebraMap K E ζ - 1) * t‖₊ = ω * ρ := by
    rw [nnnorm_mul, nnnorm_primitiveRoot_sub_one_eq_padicFactorialRadius hζE, ht.nnnorm_eq]
  have hu : ‖ζ‖₊ = 1 := nnnorm_primitiveRoot_eq_one hp.ne_zero hζ
  have ha : ‖algebraMap K E ζ‖₊ = 1 := nnnorm_primitiveRoot_eq_one hp.ne_zero hζE
  have hR := capped_gaussEulerRadius_pow_of_christol_descent p hζE hu ha
    ht G D H hSummable (hCov hu) hPullback (by rw [hDistance]; exact hAbove)
  let τ' := (TateDisk.taylor (ρ ^ p)).comp (TateDisk.translateToGaussPoint (ht.pow hp.pos))
  have hScale : τ'.mapMatrix ((p : K)⁻¹ • D) = (p : E)⁻¹ • τ'.mapMatrix D := by
    ext i j : 1
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Algebra.smul_def, map_mul]
    have hConst : τ' (algebraMap K (TateDisk K (ρ ^ p)) ((p : K)⁻¹)) = PowerSeries.C E ((p : E)⁻¹) := by
      rw [RingHom.comp_apply]
      change TateDisk.taylor (ρ ^ p)
        (TateDisk.translateToGaussPoint (ht.pow hp.pos) (TateDisk.ofPolynomial (Polynomial.C ((p : K)⁻¹)))) = _
      rw [TateDisk.translateToGaussPoint_ofPolynomial, Polynomial.map_C, Polynomial.taylor_C,
        show (TateDisk.ofPolynomial (Polynomial.C (algebraMap K E ((p : K)⁻¹))) :
          TateDisk E (ρ ^ p)) = algebraMap E _ (algebraMap K E ((p : K)⁻¹)) from rfl,
        TateDisk.taylor_algebraMap, map_inv₀, map_natCast]
    rw [hConst]
    simp [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.smul_def,
      PowerSeries.algebraMap_apply]
  refine ⟨H, D, hH, hEquation, hOrd, ?_, hSummable, hCov, hPullback⟩
  change min ((ρ : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius
    (localEulerFundamentalMatrix (t ^ p) (τ'.mapMatrix ((p : K)⁻¹ • D)))) = _
  rw [hScale]
  exact hR

/-- At unit radius, the capped ordinary and generic radii are raised to
the cover degree. -/
theorem exists_analyticChristolConnection_generic_radius
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    [Fact (0 < (1 : ℝ≥0) ^ p)]
    {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (G : Matrix (Fin d) (Fin d) (TateDisk K 1))
    (hAbove : (padicFactorialRadius p : ℝ≥0∞) <
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G)))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    ∃ (H : (Matrix (Fin d) (Fin d) (TateDisk K 1))ˣ)
      (D : Matrix (Fin d) (Fin d) (TateDisk K ((1 : ℝ≥0) ^ p))),
      (TateDisk.evalAtZero 1).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K 1)) = 1 ∧
      let Z := ((TateDisk.taylor 1).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K 1)) * Y).map
        (downsamplePowerSeries p)
      let hp : p.Prime := Fact.out
      (TateDisk.taylor ((1 : ℝ≥0) ^ p)).mapMatrix D * Z =
        (p : K) • Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M ∧
      min (1 : ℝ≥0∞) (matrixPowerSeriesRadius Z) = (min 1 (matrixPowerSeriesRadius Y)) ^ p ∧
      min (1 : ℝ≥0∞) (matrixPowerSeriesRadius
          (gaussPointEulerFundamentalMatrix (ht.pow hp.pos) ((p : K)⁻¹ • D))) =
        (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G))) ^ p := by
  obtain ⟨H, D, hH, hEq, hOrd, hGen, _, _, _⟩ :=
    exists_analyticChristolConnection_with_gauss_covariance p ht G
      (by simpa only [mul_one, ENNReal.coe_one] using hAbove) hζ Y M hSplit hRoots hY hY₀
  exact ⟨H, D, hH, hEq, by simpa only [one_pow, ENNReal.coe_one] using hOrd,
    by simpa only [one_pow, ENNReal.coe_one] using hGen⟩

end EValuesFactorization
