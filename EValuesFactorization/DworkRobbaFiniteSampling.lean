import EValuesFactorization.FinitePadicGaussSampling
import EValuesFactorization.NilpotentEulerCoefficientBound
import EValuesFactorization.DworkRobbaInitialCoefficients

/-! Effective bounds for the generic matrix by sampling its coefficient polynomials. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries Matrix

namespace EValuesFactorization

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]

private theorem gauss_bounded_shifted_connection {t : L} (ht : ‖t‖₊ ≤ 1) (T U : K[X])
    (hT : gaussNNNorm 1 T ≤ 1) (hT₀ : ‖T.eval₂ (algebraMap K L) t‖₊ = 1)
    (hU : gaussNNNorm 1 U ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff L n ((polynomialTaylorAt t U) * (polynomialTaylorAt t T)⁻¹)‖ ≤ 1 := by
  have hBound (P : K[X]) (hP : gaussNNNorm 1 P ≤ 1) (j : ℕ) :
      ‖PowerSeries.coeff L j (polynomialTaylorAt t P)‖₊ ≤ 1 := by
    rw [coeff_polynomialTaylorAt]
    apply (nnnorm_eval₂_le_unitGaussNorm (hasseDeriv j P) ht).trans
    simpa only [one_pow, mul_one] using (gaussNNNorm_hasseDeriv_mul_pow_le 1 P j).trans hP
  let f := polynomialTaylorAt t T
  have hc : ‖PowerSeries.constantCoeff L f‖₊ = 1 := by
    rw [show PowerSeries.constantCoeff L f = T.eval₂ (algebraMap K L) t from
      constantCoeff_polynomialTaylorAt t T, hT₀]
  have hf : PowerSeries.constantCoeff L f ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at hc
    exact zero_ne_one hc
  have hInv (j : ℕ) : ‖PowerSeries.coeff L j f⁻¹‖₊ ≤ 1 := by
    have h := powerSeries_inv_weightedCoeff_le_of_dominantConstant f 1 hf
      (fun j => by simpa only [one_pow, mul_one, hc] using hBound T hT j) j
    simpa only [one_pow, mul_one, hc, inv_one] using h
  rw [PowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro a _
  rw [norm_mul]
  have h₁ : ‖PowerSeries.coeff L a.1 (polynomialTaylorAt t U)‖ ≤ 1 :=
    NNReal.coe_le_coe.mpr (hBound U hU a.1)
  have h₂ : ‖PowerSeries.coeff L a.2 f⁻¹‖ ≤ 1 := NNReal.coe_le_coe.mpr (hInv a.2)
  simpa only [one_mul] using mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one

omit [IsUltrametricDist K] [IsUltrametricDist L] [NormedAlgebra K L] in
private theorem powerSeriesRadius_le_of_coeffNorm_le (f : K⟦X⟧) (g : L⟦X⟧)
    (h : ∀ n : ℕ, ‖PowerSeries.coeff L n g‖ ≤ ‖PowerSeries.coeff K n f‖) :
    powerSeriesRadius f ≤ powerSeriesRadius g := by
  let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)
  let G := FormalMultilinearSeries.ofScalars L (fun n => PowerSeries.coeff L n g)
  change F.radius ≤ G.radius
  rw [FormalMultilinearSeries.radius]
  refine iSup_le fun r => iSup_le fun C => iSup_le fun hC => G.le_radius_of_bound C fun n => ?_
  simp only [F, G, FormalMultilinearSeries.ofScalars_norm] at hC ⊢
  exact (mul_le_mul_of_nonneg_right (h n) (pow_nonneg (NNReal.coe_nonneg _) _)).trans (hC n)

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1700000 in
/-- The good-place generic matrix obeys a polynomial coefficient allowance
that suffices for summation over the finite places. For each coefficient, a
finite p-adic field realizes its norm and the norm of the clearing exactly. -/
theorem norm_gaussPointFundamentalCoeff_le_of_finitePadicSampling
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [CharZero K]
    {d : ℕ} (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    (n : ℕ) (i j : Fin (d + 1)) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
      (p : ℝ) ^ ((d + 1) * (1 + Nat.log p n)) / (gaussPointMatrixCappedRadius T U 0).toReal ^ n := by
  let P := dividedPolynomialConnectionSequence T U n i j
  let Y := gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U
  have hGeneric (k : ℕ) (a b : Fin (d + 1)) :
      gaussNNNorm 1 (dividedPolynomialConnectionSequence T U k a b) =
        ‖PowerSeries.coeff _ k (Y a b)‖₊ := by
    simpa only [Y, hTnorm, one_pow, mul_one] using
      gaussNNNorm_dividedPolynomialConnectionSequence T hT U k a b
  by_cases hP : P = 0
  · have h := hGeneric n i j
    change gaussNNNorm 1 P = ‖PowerSeries.coeff _ n (Y i j)‖₊ at h
    rw [hP, gaussNNNorm_zero] at h
    change ‖PowerSeries.coeff _ n (Y i j)‖ ≤ _
    rw [← coe_nnnorm, ← h, NNReal.coe_zero]
    positivity
  let q := p * (T * P).natDegree + 1
  let L' := PrimitiveRootExtension K q
  letI : NontriviallyNormedField L' := finitePadicExtensionNormedField (K := K) (L := L') p
  letI : NormedAlgebra K L' := finitePadicExtensionNormedAlgebra (K := K) (L := L') p
  letI : IsUltrametricDist L' := finitePadicExtension_isUltrametricDist (K := K) (L := L') p
  letI : NormedAlgebra ℚ_[p] L' := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L') p
  letI : FiniteDimensional ℚ_[p] L' := finitePadicExtension_finiteDimensional p (K := K) (L := L')
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap K L').injective
  obtain ⟨t, ht, htT, htP⟩ := exists_finitePadic_eval₂_eq_unitGaussNorm_of_pair p T P hT hP
  rw [hTnorm] at htT
  let f := algebraMap K L'
  have hTt : (T.map f).eval t ≠ 0 := by
    rw [eval_map]
    intro hz
    rw [hz, nnnorm_zero] at htT
    exact zero_ne_one htT
  let A := ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t
  let V := formalFundamentalMatrix A
  let G : Matrix (Fin (d + 1)) (Fin (d + 1)) L'⟦X⟧ := (PowerSeries.X : L'⟦X⟧) • A
  have hPoly (B : K[X]) : ordinaryPointPolynomialSeries t (B.map f) = polynomialTaylorAt t B := by
    change (↑(ordinaryPointPolynomialShift t (B.map f)) : L'⟦X⟧) = ↑(Polynomial.taylor t (B.map f))
    rw [ordinaryPointPolynomialShift_apply, Polynomial.taylor_apply]
  have hG (k : ℕ) (a b : Fin (d + 1)) : ‖PowerSeries.coeff L' k (G a b)‖ ≤ 1 := by
    change ‖PowerSeries.coeff L' k (PowerSeries.X * A a b)‖ ≤ 1
    cases k with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
        rw [PowerSeries.coeff_succ_X_mul]
        change ‖PowerSeries.coeff L' k (ordinaryPointPolynomialSeries t ((U a b).map f) *
          (ordinaryPointPolynomialSeries t (T.map f))⁻¹)‖ ≤ 1
        rw [hPoly, hPoly]
        exact gauss_bounded_shifted_connection ht.le T (U a b) hTnorm.le htT (hU a b) k
  have hV (k : ℕ) (a b : Fin (d + 1)) :
      ‖PowerSeries.coeff L' k (V a b)‖₊ = ‖(dividedPolynomialConnectionSequence T U k a b).eval₂ f t‖₊ := by
    change ‖PowerSeries.coeff L' k (formalFundamentalMatrix
      (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t) a b)‖₊ = _
    rw [ordinaryPoint_fundamental_coeff _ _ _ hTt, ← dividedPolynomialConnectionSequence_mapCoeff,
      eval_map, eval_map, nnnorm_div, nnnorm_pow, htT, one_pow, div_one]
  have hRad : matrixPowerSeriesRadius Y ≤ matrixPowerSeriesRadius V := by
    refine le_iInf fun a => le_iInf fun b => ?_
    exact (matrixPowerSeriesRadius_le_entry Y a b).trans
      (powerSeriesRadius_le_of_coeffNorm_le (Y a b) (V a b) fun k => by
        rw [← coe_nnnorm, ← coe_nnnorm, hV k a b, ← hGeneric k a b]
        exact NNReal.coe_le_coe.mpr (nnnorm_eval₂_le_unitGaussNorm _ ht.le))
  have hEq : V.map powerSeriesEuler = G * V - V * (PowerSeries.C L').mapMatrix 0 := by
    rw [map_zero, mul_zero, sub_zero]
    change V.map powerSeriesEuler = (PowerSeries.X • A) * V
    rw [Matrix.smul_mul]
    exact Matrix.ext fun a b => congrArg (fun z : L'⟦X⟧ => PowerSeries.X * z)
      (congrArg (fun F : Matrix (Fin (d + 1)) (Fin (d + 1)) L'⟦X⟧ => F a b)
        (formalFundamentalMatrix_derivative A))
  let R := (gaussPointMatrixCappedRadius T U 0).toNNReal
  have hR₁ : gaussPointMatrixCappedRadius T U 0 ≤ 1 := by
    unfold gaussPointMatrixCappedRadius
    exact (min_le_left _ _).trans_eq (by simp)
  have hR_eq : (R : ℝ≥0∞) = gaussPointMatrixCappedRadius T U 0 :=
    ENNReal.coe_toNNReal (hR₁.trans_lt ENNReal.one_lt_top).ne
  have hR : 0 < R := by
    exact_mod_cast gaussPointMatrixCappedRadius_toReal_pos_padic p T hT U 0
  have hRY : (R : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y := by
    have hRadius (r : ℝ≥0) (hr : 0 < r) (he : r = 1) :
        matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) = matrixPowerSeriesRadius Y := by
      subst r
      rfl
    rw [hR_eq]
    unfold gaussPointMatrixCappedRadius
    rw [hRadius _ _ (by rw [Real.exp_zero, Real.toNNReal_one])]
    exact min_le_right _ _
  have hBound := nilpotentEulerReduction_coeff_prefix_bound p d n L' G V 0 IsNilpotent.zero
    (formalFundamentalMatrix_constantCoeff A) hEq R hR (by exact_mod_cast (hR_eq.trans_le hR₁))
    (hRY.trans hRad) 1 le_rfl hG n le_rfl i j
  have hSample : ‖PowerSeries.coeff L' n (V i j)‖ = ‖PowerSeries.coeff _ n (Y i j)‖ := by
    rw [← coe_nnnorm, ← coe_nnnorm, hV, ← hGeneric]
    exact congrArg NNReal.toReal htP
  rw [hSample, one_pow, one_mul] at hBound
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hR : 0 < (R : ℝ)) _)).mpr
    (by simpa only [mul_comm] using hBound)

/-- Below the residue characteristic the coefficients are integral. Above
it, twice the rank absorbs the fixed allowance in the sampling estimate. -/
theorem norm_gaussPointFundamentalCoeff_le_polynomialAllowance
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [CharZero K]
    {d : ℕ} (T : K[X]) (hT : T ≠ 0) (hTnorm : gaussNNNorm 1 T = 1)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X]) (hU : ∀ i j, gaussNNNorm 1 (U i j) ≤ 1)
    (n : ℕ) (i j : Fin (d + 1)) :
    ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U i j)‖ ≤
      (p : ℝ) ^ ((2 * (d + 1)) * Nat.log p n) / (gaussPointMatrixCappedRadius T U 0).toReal ^ n := by
  have hp := (Fact.out : p.Prime)
  let R := (gaussPointMatrixCappedRadius T U 0).toReal
  have hR : 0 < R := gaussPointMatrixCappedRadius_toReal_pos_padic p T hT U 0
  have hR₁ : R ≤ 1 := by
    apply (ENNReal.toReal_mono ENNReal.one_ne_top ?_).trans_eq ENNReal.toReal_one
    unfold gaussPointMatrixCappedRadius
    exact (min_le_left _ _).trans_eq (by simp)
  by_cases hn : n < p
  · refine (norm_gaussPointFundamentalCoeff_le_one_of_lt_prime p T hT hTnorm U hU hn i j).trans ?_
    rw [Nat.log_of_lt hn, mul_zero, pow_zero]
    exact (le_div_iff₀ (pow_pos hR _)).mpr (by simpa using pow_le_one₀ hR.le hR₁ (n := n))
  · have hLog : 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hp.one_lt (by simpa using le_of_not_gt hn)
    have hExp : (d + 1) * (1 + Nat.log p n) ≤ (2 * (d + 1)) * Nat.log p n := by
      calc
        _ ≤ (d + 1) * (Nat.log p n + Nat.log p n) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hLog _)
        _ = _ := by ring
    refine (norm_gaussPointFundamentalCoeff_le_of_finitePadicSampling p T hT hTnorm U hU n i j).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hExp) (pow_nonneg hR.le _)

open Filter NumberField
open scoped Asymptotics Classical

/-- The strict and broad Bombieri budgets of the actual generic matrix give
strict and broad denominators for its divided connection polynomials. -/
theorem numberFieldGalochkinDenominator_of_finitePadicSampling
    {F : Type*} [Field F] [NumberField F] {d : ℕ} (T : F[X]) (hT : T ≠ 0)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) F[X]) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) n,
      numberFieldConnectionDefect T U v
    ∃ denom : ℕ → ℕ, (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ i j k, IsIntegral ℤ
        ((denom n : F) * (dividedPolynomialConnectionSequence T U m i j).coeff k)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ n) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  apply numberFieldGalochkinDenominator_of_dworkRobba_exponent (2 * (d + 1)) T hT U ∅
  intro v _ _ hTv hUv
  exact norm_gaussPointFundamentalCoeff_le_polynomialAllowance (finitePlaceRationalPrime v)
    (finitePlacePolynomial v T) (Polynomial.map_ne_zero hT) hTv (finitePlacePolynomialMatrix v U) hUv

end EValuesFactorization
