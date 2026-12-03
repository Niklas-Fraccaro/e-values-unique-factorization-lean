import EValuesFactorization.FourierRadiusDefectBudget
import EValuesFactorization.NumberFieldLaurentRadiusComparison
import EValuesFactorization.NumberFieldTameReciprocalRadius
import EValuesFactorization.RationalFourierLaurentRadius
import EValuesFactorization.RationalFourierRegularClearing

/-! From the ordinary radius of the actual Fourier frame to its original generic defect. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin d
local notation "F" => RatFunc K
local notation "L" => K⸨X⸩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A lower bound for the forward Laurent prefactor alone controls the original
ordinary clearing of an Euler system with nilpotent residue. -/
theorem finitePlace_clearedLaurentEuler_defect_le_of_radius
    (v : FinitePlace K) (S : K[X]) (hS : S ≠ 0) (U : Matrix ι ι K[X])
    (A : Matrix ι ι F) (hClear : ∀ i j, algebraMap K[X] F (U i j) = algebraMap K[X] F S * A i j)
    (D : ℕ) (hSdeg : (S * X).natDegree ≤ D) (hUdeg : ∀ i j, (U i j).natDegree ≤ D)
    (V : (Matrix ι ι L)ˣ) (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hV : V.val.map laurentEuler + V.val * M.map (algebraMap K L) =
      A.map ordinaryLaurentExpansion * V.val)
    {R : ℝ≥0∞} (hRpos : 0 < R) (hR₁ : R ≤ 1)
    (hRadius : R ≤ matrixLaurentRadius (finitePlaceLaurentUnit v V).val) :
    numberFieldConnectionDefect (S * X) U v ≤ (1 + (D : ℝ)) * radiusDefect 1 R.toReal := by
  let E := FinitePlacePadicCompletion v
  let e : K →+* E := finitePlacePadicEmbedding v
  let Sᵥ : E[X] := finitePlacePolynomial v S
  let Uᵥ : Matrix ι ι E[X] := finitePlacePolynomialMatrix v U
  let Vᵥ : (Matrix ι ι E⸨X⸩)ˣ := finitePlaceLaurentUnit v V
  let Y : Matrix ι ι E⸨X⸩ := Vᵥ.val
  let Mᵥ : Matrix ι ι E := e.mapMatrix M
  let T := Sᵥ * X
  let f := algebraMap E[X] E⸨X⸩
  let c := algebraMap E E⸨X⸩
  have hC : (HahnSeries.C : K →+* L) = algebraMap K L := by
    apply RingHom.ext
    intro a
    exact (LaurentSeries.algebraMap_apply K a).symm
  have hCMatrix : (HahnSeries.C : K →+* L).mapMatrix M = M.map (algebraMap K L) :=
    Matrix.ext fun i j => RingHom.congr_fun hC (M i j)
  have hEntry : algebraMap K[X] L S • A.map ordinaryLaurentExpansion =
      (algebraMap K[X] L).mapMatrix U := by
    apply Matrix.ext
    intro i j
    have h := congrArg ordinaryLaurentExpansion (hClear i j)
    simpa only [map_mul, ordinaryLaurentExpansion_polynomial] using h.symm
  have hCleared : algebraMap K[X] L S • (V.val.map laurentEuler +
      V.val * (HahnSeries.C : K →+* L).mapMatrix M) = (algebraMap K[X] L).mapMatrix U * V.val := by
    rw [hCMatrix, hV, ← Matrix.smul_mul, hEntry]
  have hMap : f Sᵥ • (Y.map laurentEuler + Y * c.mapMatrix Mᵥ) =
      f.mapMatrix Uᵥ * Y := by
    have h := map_clearedLaurentEuler_equation e S U V.val M 0 (by
      simpa only [single_zero_one, one_smul] using hCleared)
    have hc : (HahnSeries.C : E →+* E⸨X⸩) = c := by
      apply RingHom.ext
      intro a
      exact (LaurentSeries.algebraMap_apply E a).symm
    simpa only [hc, single_zero_one, one_smul] using h
  have hT : T ≠ 0 := mul_ne_zero ((Polynomial.map_ne_zero_iff e.injective).mpr hS) X_ne_zero
  have hTmap : finitePlacePolynomial v (S * X) = T := by
    change (S * X).map e = S.map e * X
    rw [Polynomial.map_mul, Polynomial.map_X]
  have hTdeg : T.natDegree ≤ D := hTmap ▸ Polynomial.natDegree_map_le.trans hSdeg
  have hUvdeg (i j : ι) : (Uᵥ i j).natDegree ≤ D :=
    Polynomial.natDegree_map_le.trans (hUdeg i j)
  have hX : f (X : E[X]) = single (1 : ℤ) (1 : E) := by
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, ofPowerSeries_X]
  have hTf : f T = single (1 : ℤ) (1 : E) * f Sᵥ := by
    change f (Sᵥ * X) = _
    rw [map_mul, hX, mul_comm]
  have hEuler : f T • Y.map laurentEuler =
      single (1 : ℤ) (1 : E) • (f.mapMatrix Uᵥ * Y) - f T • (Y * c.mapMatrix Mᵥ) := by
    apply eq_sub_of_add_eq
    rw [← smul_add, hTf, mul_smul, hMap]
  have hNilᵥ : IsNilpotent Mᵥ := hNil.map e.mapMatrix
  have hChar : Mᵥ.charpoly = X ^ Fintype.card ι :=
    sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (Mᵥ.isNilpotent_charpoly_sub_pow_of_isNilpotent hNilᵥ))
  have hSplit : Mᵥ.charpoly.Splits (RingHom.id E) := by
    rw [hChar]
    exact splits_X_pow _ _
  have hRoots (a : E) (ha : a ∈ Mᵥ.charpoly.roots) :
      ∃ z : ℤ_[finitePlaceRationalPrime v], algebraMap ℤ_[finitePlaceRationalPrime v] E z = a := by
    rw [hChar, roots_X_pow] at ha
    have h : d ≠ 0 ∧ a = 0 := by simpa using ha
    have hz := h.2
    exact ⟨0, by simp [hz]⟩
  have hDet : Y.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp Vᵥ.isUnit)
  have hRfin : R ≠ ⊤ := (hR₁.trans_lt ENNReal.one_lt_top).ne
  have hReal : 0 < R.toReal := ENNReal.toReal_pos hRpos.ne' hRfin
  have hReal₁ : R.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hR₁
  have hRealRadius : ENNReal.ofReal R.toReal ≤ matrixLaurentRadius Y :=
    ENNReal.ofReal_toReal_le.trans hRadius
  obtain ⟨_, hCompare⟩ := log_ordinary_generic_matrix_radius_defect_le_of_regularSingular_laurent
    (finitePlaceRationalPrime v) T hT Uᵥ D hTdeg hUvdeg Mᵥ hSplit hRoots Y hDet hEuler
    hReal (y := 0) (Real.log_nonpos hReal.le hReal₁) hRealRadius
  unfold numberFieldConnectionDefect numberFieldConnectionGenericRadius
  rw [hTmap]
  apply max_le (mul_nonneg (by positivity) (radiusDefect_nonneg 1 _))
  rw [Real.exp_zero] at hCompare
  exact hCompare.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

set_option maxHeartbeats 1500000 in
/-- At a tame finite place, the original rational Fourier connection's defect
is controlled by the ordinary source log-mode radii in its Laurent-supported basis. -/
theorem finitePlace_rationalFourier_defect_le_of_sourceLogRadii
    (v : FinitePlace K) (q : ℕ) (hq : q ≠ 0) (hTame : ¬ finitePlaceRationalPrime v ∣ q)
    (A : Matrix ι ι (LaurentPolynomial K)) (basis : Basis ι F (RationalFourierSpace A))
    (hLaurent : ∀ i, ∃ w : ι → LaurentPolynomial K,
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap w))
    (m : ι → ℤ) (a : ι → ℚ) (ha : ∀ j (z : ℤ), a j ≠ (z : ℚ))
    (haK : ∀ j (z : ℤ), (a j : K) ≠ (z : K))
    (hDen : ∀ j, ¬ finitePlaceRationalPrime v ∣ (a j).den)
    (p : Matrix ι ι L[X]) (V : (Matrix ι ι L)ˣ) (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hEntry : ∀ (i j : ι) (w : ι → LaurentPolynomial K) (f : L[X]),
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap w) →
      logPolynomialToCoefficientSeries f =
        fourierLogBlockEquiv (a j : K) (haK j)
          (logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) w) →
      V.val i j = single (m j) (1 : K) * stage38_laurentRamification q hq (f.coeff 0))
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U W : Matrix ι ι K[X])
    (D : ℕ) (hSdeg : (S * X).natDegree ≤ D) (hWdeg : ∀ i j, (W i j).natDegree ≤ D)
    (hOriginal : ∀ i j, algebraMap K[X] F (U i j) = algebraMap K[X] F T *
      basis.repr (rationalFourierDifferentiation A (basis i)) j)
    (hEuler : ∀ i j, algebraMap K[X] F (W i j) = algebraMap K[X] F S *
      ((q : K) • rationalFourierEulerMatrix q hq
        (Matrix.of fun l k => basis.repr (rationalFourierDifferentiation A (basis l)) k)) i j)
    (hV : V.val.map laurentEuler + V.val * M.map (algebraMap K L) =
      (((q : K) • rationalFourierEulerMatrix q hq
        (Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j)).map
          ordinaryLaurentExpansion) * V.val)
    (r : ℝ≥0∞) (hr : 0 < r)
    (hModes : ∀ k : ℕ, r ≤ matrixLaurentRadius
      (p.map fun f => laurentSeriesMap (finitePlacePadicEmbedding v) (f.coeff k))) :
    numberFieldConnectionDefect T U v ≤ (1 + (D : ℝ)) *
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) r := by
  let prime := finitePlaceRationalPrime v
  let π := padicFactorialRadius prime
  let R := cappedFourierOrdinaryRadius π r
  let B : Matrix ι ι F := Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j
  have hR₁ : R ≤ 1 := min_le_left _ _
  have hRpos : 0 < R := lt_min zero_lt_one (ENNReal.div_pos hr.ne' ENNReal.coe_ne_top)
  have hRpow : R ^ q ≤ r / (π : ℝ≥0∞) := by
    rw [← ENNReal.rpow_natCast]
    exact (ENNReal.rpow_le_self_of_le_one hR₁ (by exact_mod_cast Nat.pos_of_ne_zero hq)).trans
      (min_le_right _ _)
  have hRadius := le_matrixLaurentRadius_of_rationalFourierLaurentBasis prime
    (finitePlacePadicEmbedding v) A basis hLaurent q hq m a ha haK hDen p V.val hEntry r R hModes hRpow
  have hCompare := finitePlace_clearedLaurentEuler_defect_le_of_radius v S hS W
    ((q : K) • rationalFourierEulerMatrix q hq B) hEuler D hSdeg hWdeg V M hNil hV hRpos hR₁ hRadius
  rw [finitePlace_rationalFourierEuler_defect_eq_of_tame v q hq hTame B T S hT hS U W hOriginal hEuler]
  have hDefect : radiusDefect 1 R.toReal = fourierOrdinaryRadiusDefect π r := by
    unfold radiusDefect
    exact max_eq_right (fourierOrdinaryRadiusDefect_nonneg π hr)
  exact hDefect ▸ hCompare

end EValuesFactorization
