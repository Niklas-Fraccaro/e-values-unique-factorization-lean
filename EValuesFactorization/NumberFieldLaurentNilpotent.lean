import EValuesFactorization.NilpotentEulerCoefficientBound
import EValuesFactorization.LaurentNilpotentReduction
import EValuesFactorization.LaurentLocalBudget
import EValuesFactorization.NumberFieldLaurentDenominatorTransfer

/-! Effective local and global denominators for Laurent frames with nilpotent residue. -/

noncomputable section

open HahnSeries NumberField Finset Filter Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries Matrix NNReal ENNReal Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

omit [NumberField K] in
private theorem split_rat_roots_of_nilpotent (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hM : IsNilpotent M) : M.charpoly.Splits (RingHom.id K) ∧
      ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a := by
  have hMChar : M.charpoly = X ^ Fintype.card (Fin (d + 1)) :=
    sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (M.isNilpotent_charpoly_sub_pow_of_isNilpotent hM))
  rw [hMChar]
  refine ⟨splits_X_pow _ _, fun a ha => ?_⟩
  rw [roots_X_pow] at ha
  have h : a = 0 := by simpa using ha
  exact ⟨0, by simp [h]⟩

set_option maxHeartbeats 3000000 in
/-- The local coefficient estimate for the actual Laurent prefactor and its
inverse follows from the nilpotent Frobenius coefficient bound. Neither the
finite Laurent normalization nor its shifted reconstruction changes the
radius entering the estimate. -/
theorem exists_finitePlace_laurent_nilpotent_prefix_estimate
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hNil : IsNilpotent M)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀)
    (s : ℤ) (A : ℕ) (hA : 0 < A) :
    ∃ (bad : Finset (FinitePlace K)) (γ κ : ℝ), 0 ≤ γ ∧ 0 ≤ κ ∧ ∀ n v, v ∉ bad →
      ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤
        Real.exp (γ * (n + 1 : ℝ) * numberFieldLaurentOrdinaryDefect Y v +
          κ * ((1 + (Nat.log (finitePlaceRationalPrime v) (A * (n + 1)) : ℝ)) *
            Real.log (finitePlaceRationalPrime v : ℝ))) := by
  let J := Fin (d + 1)
  obtain ⟨hSplit, hRat⟩ := split_rat_roots_of_nilpotent M hNil
  obtain ⟨L, U', Z, hZ₀, hFactor, hZ, _⟩ := exists_normalized_clearedLaurentEuler_equation T U Y M hY
  have hUnitZ : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hZ₀, Matrix.det_one]; exact isUnit_one))
  obtain ⟨V, hV⟩ := hUnitZ
  let W : Matrix J J K⟦X⟧ := ↑V⁻¹
  have hZW : Z * W = 1 := hV ▸ V.mul_inv
  have hWZ : W * Z = 1 := hV ▸ V.inv_mul
  let P : Matrix J J (LaurentPolynomial K) := L
  let Pi : Matrix J J (LaurentPolynomial K) := ↑L⁻¹
  let ψ := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := J)
  let φ := (ofPowerSeries ℤ K).mapMatrix (m := J)
  let τ := Polynomial.coeToPowerSeries.ringHom (R := K)
  have hInv : (↑Y⁻¹ : Matrix J J K⸨X⸩) = φ W * ψ Pi := by
    apply Y.isUnit.mul_left_cancel
    change (Y : Matrix J J K⸨X⸩) * (↑Y⁻¹ : Matrix J J K⸨X⸩) =
      (Y : Matrix J J K⸨X⸩) * (φ W * ψ Pi)
    rw [Y.mul_inv, hFactor]
    change 1 = (ψ P * φ Z) * (φ W * ψ Pi)
    rw [mul_assoc, ← mul_assoc (φ Z) (φ W), ← map_mul, hZW, map_one, one_mul,
      ← map_mul, show P * Pi = 1 from L.mul_inv, map_one]
  obtain ⟨l, Q, hQ⟩ := exists_polynomialMatrix_of_laurent_shift P
  obtain ⟨li, Qi, hQi⟩ := exists_polynomialMatrix_of_laurent_shift Piᵀ
  let q := (s + (max l li : ℕ) : ℤ).toNat
  have hl : s + (l : ℤ) ≤ q := by
    have hMax : (l : ℤ) ≤ (max l li : ℕ) := by exact_mod_cast le_max_left l li
    dsimp [q]
    omega
  have hli : s + (li : ℤ) ≤ q := by
    have hMax : (li : ℤ) ≤ (max l li : ℕ) := by exact_mod_cast le_max_right l li
    dsimp [q]
    omega
  have hShift : φ (τ.mapMatrix Q * Z) =
      single (l : ℤ) (1 : K) • (Y : Matrix J J K⸨X⸩) := by
    rw [map_mul, hQ, Matrix.smul_mul, hFactor]
  have hShiftInv : φ (τ.mapMatrix Qi * Wᵀ) =
      single (li : ℤ) (1 : K) • (↑Y⁻¹ : Matrix J J K⸨X⸩)ᵀ := by
    rw [map_mul, hQi, Matrix.smul_mul, hInv, Matrix.transpose_mul]
    rfl
  obtain ⟨badT, hT⟩ := exists_finitePlace_good_laurent_clearing T hT₀ M
  obtain ⟨badU, hU⟩ := exists_finitePlace_unitGaussNorm (univ : Finset (J × J)) (fun ij => U' ij.1 ij.2)
  obtain ⟨badQ, hQPlace⟩ := exists_finitePlace_unitGaussNorm (univ : Finset (J × J)) (fun ij => Q ij.1 ij.2)
  obtain ⟨badQi, hQiPlace⟩ := exists_finitePlace_unitGaussNorm (univ : Finset (J × J)) (fun ij => Qi ij.1 ij.2)
  refine ⟨(badT ∪ badU) ∪ (badQ ∪ badQi), (q + 1 : ℝ), (((d + 1) * (q + 1) : ℕ) : ℝ),
    by positivity, Nat.cast_nonneg _, ?_⟩
  intro n v hv
  let F := FinitePlacePadicCompletion v
  let p := finitePlaceRationalPrime v
  let f := finitePlacePadicEmbedding v
  let Tᵥ := T.map f
  let Uᵥ := (Polynomial.mapRingHom f).mapMatrix U'
  let Zᵥ := (PowerSeries.map f).mapMatrix Z
  let Wᵥ := (PowerSeries.map f).mapMatrix W
  let Mᵥ := f.mapMatrix M
  obtain ⟨hTᵥ₀, hTᵥ, _⟩ := hT v (fun h => hv (mem_union_left _ (mem_union_left _ h)))
  have hUᵥ (m : ℕ) (i j : J) : ‖(Uᵥ i j).coeff m‖₊ ≤ 1 := by
    have hGood := hU v (fun h => hv (mem_union_left _ (mem_union_right _ h))) (i, j) (mem_univ _)
    change ‖(finitePlacePolynomial v (U' i j)).coeff m‖₊ ≤ 1
    simpa only [one_pow, mul_one] using
      (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v (U' i j)) m).trans hGood
  have hNormQ (k : ℕ) (i j : J) : ‖f ((Q i j).coeff k)‖ ≤ 1 := by
    have hGood := hQPlace v (fun h => hv (mem_union_right _ (mem_union_left _ h))) (i, j) (mem_univ _)
    exact_mod_cast (show ‖f ((Q i j).coeff k)‖₊ ≤ 1 by
      simpa only [one_pow, mul_one, finitePlacePolynomial, Polynomial.coeff_map] using
        (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v (Q i j)) k).trans hGood)
  have hNormQi (k : ℕ) (i j : J) : ‖f ((Qi i j).coeff k)‖ ≤ 1 := by
    have hGood := hQiPlace v (fun h => hv (mem_union_right _ (mem_union_right _ h))) (i, j) (mem_univ _)
    exact_mod_cast (show ‖f ((Qi i j).coeff k)‖₊ ≤ 1 by
      simpa only [one_pow, mul_one, finitePlacePolynomial, Polynomial.coeff_map] using
        (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v (Qi i j)) k).trans hGood)
  obtain ⟨hZᵥ₀, hEqᵥ⟩ := clearedEulerReduction_map_coefficients f T U' Z M hZ₀ hZ
  obtain ⟨G, hG, hEuler⟩ := exists_integral_eulerMatrix_of_cleared Tᵥ Uᵥ hTᵥ₀ hTᵥ hUᵥ Zᵥ Mᵥ hEqᵥ
  have hNilᵥ : IsNilpotent Mᵥ := by
    obtain ⟨e, he⟩ := hNil
    refine ⟨e, ?_⟩
    change (f.mapMatrix M) ^ e = 0
    rw [← map_pow, he, map_zero]
  have hZWᵥ : Zᵥ * Wᵥ = 1 := by
    change (PowerSeries.map f).mapMatrix Z * (PowerSeries.map f).mapMatrix W = 1
    rw [← map_mul, hZW, map_one]
  have hWZᵥ : Wᵥ * Zᵥ = 1 := by
    change (PowerSeries.map f).mapMatrix W * (PowerSeries.map f).mapMatrix Z = 1
    rw [← map_mul, hWZ, map_one]
  have hWᵥ₀ : (PowerSeries.constantCoeff F).mapMatrix Wᵥᵀ = 1 := by
    have h := congrArg (PowerSeries.constantCoeff F).mapMatrix hZWᵥ
    change (PowerSeries.constantCoeff F).mapMatrix (Zᵥ * Wᵥ) =
      (PowerSeries.constantCoeff F).mapMatrix (1 : Matrix J J F⟦X⟧) at h
    rw [map_mul, hZᵥ₀, one_mul, map_one] at h
    change (((PowerSeries.constantCoeff F).mapMatrix Wᵥ) : Matrix J J F)ᵀ = 1
    rw [h, Matrix.transpose_one]
  have hEulerW := transposedInverse_powerSeriesEuler G Zᵥ Wᵥ Mᵥ hZWᵥ hWZᵥ hEuler
  have hNilW : IsNilpotent (-Mᵥᵀ) := by
    obtain ⟨e, he⟩ := hNilᵥ
    refine (show IsNilpotent Mᵥᵀ from ⟨e, ?_⟩).neg
    rw [← Matrix.transpose_pow, he, Matrix.transpose_zero]
  have hGW (m : ℕ) (i j : J) : ‖PowerSeries.coeff F m ((-Gᵀ) i j)‖ ≤ 1 := by
    rw [Matrix.neg_apply, Matrix.transpose_apply, map_neg, norm_neg]
    exact hG m j i
  let a := numberFieldLaurentOrdinaryRadius Y v
  have ha : 0 < a := finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler v T U hT₀ Y M hY hSplit hRat
  let S := finitePlaceLaurentUnit v Y
  let Rcap := min 1 (min (matrixLaurentRadius (S : Matrix J J F⸨X⸩))
    (matrixLaurentRadius (↑S⁻¹ : Matrix J J F⸨X⸩)))
  have hFin : Rcap ≠ ⊤ := ((min_le_left (1 : ℝ≥0∞) _).trans_lt ENNReal.one_lt_top).ne
  let R : ℝ≥0 := Rcap.toNNReal
  have hR : (R : ℝ≥0∞) = Rcap := ENNReal.coe_toNNReal hFin
  have hRa : (R : ℝ) = a := rfl
  have hR₀ : 0 < R := NNReal.coe_pos.mp (hRa.symm ▸ ha)
  have hR₁ : R ≤ 1 := ENNReal.coe_le_coe.mp (hR.trans_le (min_le_left _ _))
  have hRZ : (R : ℝ≥0∞) ≤ matrixPowerSeriesRadius Zᵥ := by
    rw [← matrixPowerSeriesRadius_eq_of_mapped_finiteLaurentFactor f _ Z L hFactor, hR]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hRinv : (R : ℝ≥0∞) ≤ matrixPowerSeriesRadius Wᵥᵀ := by
    let Li : (Matrix J J (LaurentPolynomial K))ˣ :=
      { val := Piᵀ
        inv := Pᵀ
        val_inv := by rw [← Matrix.transpose_mul, show P * Pi = 1 from L.mul_inv, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, show Pi * P = 1 from L.inv_mul, Matrix.transpose_one] }
    have hFactorInv : (↑Y⁻¹ : Matrix J J K⸨X⸩)ᵀ = ψ Li.val * φ Wᵀ := by
      rw [hInv, Matrix.transpose_mul]
      rfl
    rw [← show (PowerSeries.map f).mapMatrix Wᵀ = Wᵥᵀ from rfl,
      ← matrixPowerSeriesRadius_eq_of_mapped_finiteLaurentFactor f _ Wᵀ Li hFactorInv, hR]
    have hTr : matrixLaurentRadius (↑S⁻¹ : Matrix J J F⸨X⸩)ᵀ =
        matrixLaurentRadius (↑S⁻¹ : Matrix J J F⸨X⸩) := by
      simp only [matrixLaurentRadius, Matrix.transpose_apply]
      exact iInf_comm
    change Rcap ≤ matrixLaurentRadius (↑S⁻¹ : Matrix J J F⸨X⸩)ᵀ
    rw [hTr]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let b := ((d + 1) * (1 + Nat.log p (n + q)))
  let D := (p : ℝ) ^ b * ((R : ℝ)⁻¹) ^ (n + q)
  have hp := (Fact.out : p.Prime)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hRa₀ : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR₀
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hBound (k : ℕ) (hk : k ≤ n + q) (c : F)
      (hc : (R : ℝ) ^ k * ‖c‖ ≤ (p : ℝ) ^ b) : ‖c‖ ≤ D := by
    have hInv : (1 : ℝ) ≤ (R : ℝ)⁻¹ := (one_le_inv₀ hRa₀).mpr (by exact_mod_cast hR₁)
    calc
      ‖c‖ ≤ (p : ℝ) ^ b * ((R : ℝ)⁻¹) ^ k := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact (le_div_iff₀ (pow_pos hRa₀ _)).mpr (by simpa only [mul_comm] using hc)
      _ ≤ D := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hInv hk) (by positivity)
  have hLocalZ := nilpotentEulerReduction_coeff_prefix_bound p d (n + q) F G Zᵥ Mᵥ hNilᵥ
    hZᵥ₀ hEuler R hR₀ hR₁ hRZ 1 le_rfl hG
  have hLocalW := nilpotentEulerReduction_coeff_prefix_bound p d (n + q) F (-Gᵀ) Wᵥᵀ (-Mᵥᵀ)
    hNilW hWᵥ₀ hEulerW R hR₀ hR₁ hRinv 1 le_rfl hGW
  have hY₁ := norm_laurentCoeff_le_of_integral_polynomial_shift v l Q Z Y hShift hNormQ s q hl n hD₀
    (fun m hm i j => by
      apply hBound m hm
      simpa only [one_pow, one_mul, Zᵥ, RingHom.mapMatrix_apply, PowerSeries.coeff_map] using hLocalZ m hm i j)
  have hY₂ := norm_laurentCoeff_le_of_integral_polynomial_shift v li Qi Wᵀ
    (↑Y⁻¹ : Matrix J J K⸨X⸩)ᵀ hShiftInv hNormQi s q hli n hD₀ (fun m hm i j => by
      apply hBound m hm
      simpa only [one_pow, one_mul, Wᵥ, Matrix.transpose_apply, RingHom.mapMatrix_apply,
        PowerSeries.coeff_map] using hLocalW m hm i j)
  have hDefect : numberFieldLaurentOrdinaryDefect Y v = Real.log ((R : ℝ)⁻¹) := by
    have hInv : (1 : ℝ) ≤ (R : ℝ)⁻¹ := (one_le_inv₀ hRa₀).mpr (by exact_mod_cast hR₁)
    change radiusDefect 1 a = _
    rw [← hRa, radiusDefect, one_div, max_eq_right (Real.log_nonneg hInv)]
  have hD : D ≤ Real.exp ((q + 1 : ℝ) * (n + 1 : ℝ) * numberFieldLaurentOrdinaryDefect Y v +
      (((d + 1) * (q + 1) : ℕ) : ℝ) * ((1 + (Nat.log p (A * (n + 1)) : ℝ)) * Real.log (p : ℝ))) := by
    have hExp := shifted_local_exponent_le p A n q d hp.one_lt hA (radiusDefect_nonneg 1 a)
    change (n + q : ℝ) * numberFieldLaurentOrdinaryDefect Y v + _ ≤ _ at hExp
    apply le_of_eq_of_le _ (Real.exp_le_exp.mpr hExp)
    have hCast : (n + q : ℝ) = ((n + q : ℕ) : ℝ) := by push_cast; rfl
    rw [hDefect, hCast, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hRa₀),
      Real.exp_log (zero_lt_one.trans hpR)]
    exact mul_comm _ _
  rintro m hm ⟨b, i, j⟩
  rw [finitePlaceLaurentUnit_laurentUnitCoeff]
  refine le_trans ?_ hD
  cases b
  · simpa only [laurentUnitCoeff, Bool.false_eq_true, if_false] using hY₁ m hm i j
  · simpa only [laurentUnitCoeff, if_true, Matrix.transpose_apply] using hY₂ m hm j i

/-- Common exponential or subfactorial denominators for the coefficients of
a Laurent matrix and inverse in the nilpotent ramified coordinate. -/
theorem numberField_laurent_denominators_of_nilpotent_residue
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (D : ℕ) (hTDegree : (T * X).natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hNil : IsNilpotent M)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect (T * X) U v
    ∃ (s : ℤ) (denom : ℕ → ℕ), (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  obtain ⟨hSplit, hRat⟩ := split_rat_roots_of_nilpotent M hNil
  apply numberField_laurent_denominators_of_effective_local_estimate T hT₀ U D hTDegree hUDegree Y M hY hSplit hRat
  intro s A hA
  obtain ⟨bad, γ, κ, hγ, hκ, hEstimate⟩ :=
    exists_finitePlace_laurent_nilpotent_prefix_estimate T hT₀ U Y M hNil hY s A hA
  exact ⟨bad, γ, κ, hγ, hκ, fun n v hv _ => hEstimate n v hv⟩

/-- The same denominator estimate can use the ordinary defect sum directly
when it is already controlled in the Laurent coordinate. -/
theorem numberField_laurent_denominators_of_nilpotent_ordinary_budget
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hNil : IsNilpotent M)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldLaurentOrdinaryDefect Y v
    ∃ (s : ℤ) (denom : ℕ → ℕ), (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  obtain ⟨hSplit, hRat⟩ := split_rat_roots_of_nilpotent M hNil
  obtain ⟨badCutoff, A, s, hA, hCutoff⟩ :=
    exists_finitePlace_laurent_largePrime_integral T U hT₀ Y M hY hSplit hRat
  obtain ⟨badLocal, γ, κ, hγ, hκ, hEstimate⟩ :=
    exists_finitePlace_laurent_nilpotent_prefix_estimate T hT₀ U Y M hNil hY s A hA
  refine ⟨s, numberField_coefficient_denominator_of_local_bounds
    (laurentUnitCoeff Y s) (badCutoff ∪ badLocal) (numberFieldLaurentOrdinaryDefect Y)
    (fun _ => radiusDefect_nonneg 1 _) A hA γ κ hγ hκ ?_ ?_ ?_⟩
  · intro n v hv _ m hm u
    rw [← finitePlaceLaurentUnit_laurentUnitCoeff]
    exact hEstimate n v (fun h => hv (mem_union_right _ h)) m hm u
  · intro n v hv hPrime m hm u
    rw [← finitePlaceLaurentUnit_laurentUnitCoeff]
    exact hCutoff n v (fun h => hv (mem_union_left _ h)) hPrime m hm u
  · intro v _
    have h := exists_finitePlace_laurent_coeff_exponential_bound Y s v
      (finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler v T U hT₀ Y M hY hSplit hRat)
    simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using h

end EValuesFactorization
