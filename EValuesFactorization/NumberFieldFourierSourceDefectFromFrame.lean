import EValuesFactorization.NumberFieldInverseFourierSourceRadius
import EValuesFactorization.NumberFieldLaurentEulerRadius
import EValuesFactorization.LaurentMatrixRadiusNormalization

/-! The normalized Fourier connection bounds the actual source log-mode defects. -/

noncomputable section

open HahnSeries LaurentPolynomial NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "PS" => PowerSeries K

private theorem le_powerSeriesRadius_of_numberFieldLaurentOrdinaryRadius
    (Z : (Matrix ι ι PS)ˣ) (v : FinitePlace K) (i j : ι) :
    ENNReal.ofReal (numberFieldLaurentOrdinaryRadius
      (Units.map (ofPowerSeries ℤ K).mapMatrix.toMonoidHom Z) v) ≤
      powerSeriesRadius (PowerSeries.map (finitePlacePadicEmbedding v) (Z.val i j)) := by
  let Z₀ := Units.map (ofPowerSeries ℤ K).mapMatrix.toMonoidHom Z
  let E := FinitePlacePadicCompletion v
  let φ := finitePlacePadicEmbedding v
  let Zv : Matrix ι ι E⟦X⟧ := (PowerSeries.map φ).mapMatrix Z.val
  have hMap : (finitePlaceLaurentUnit v Z₀).val = (ofPowerSeries ℤ E).mapMatrix Zv := by
    ext a b : 1
    exact laurentSeriesMap_ofPowerSeries φ (Z.val a b)
  unfold numberFieldLaurentOrdinaryRadius
  refine ENNReal.ofReal_toReal_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
  rw [hMap, matrixLaurentRadius_ofPowerSeries]
  exact (iInf_le _ i).trans (iInf_le _ j)

/-- The common source radius read from the normalized frame and the
p-adic factorial factor. -/
def numberFieldFourierSourceRadius (n : ℕ) (Z : (Matrix ι ι PS)ˣ) (v : FinitePlace K) : ℝ≥0∞ :=
  (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ≥0∞) *
    ENNReal.ofReal (numberFieldLaurentOrdinaryRadius
      (Units.map (ofPowerSeries ℤ K).mapMatrix.toMonoidHom Z) v) ^ n

/-- Away from finitely many places, the common source radius is positive,
bounds every log coefficient, and has defect controlled by the original
normalized connection. The radius depends only on the frame and ramification. -/
theorem exists_sourceLogRadiusBudget_of_normalizedFourierFrame
    (ρ : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : (Matrix ι ι PS)ˣ)
    (C : ℕ → Matrix ι ι K) (j : ι) {n : ℕ} (hn : 0 < n) (m : ℤ)
    (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (haK : ∀ z : ℤ, (a : K) ≠ (z : K))
    (s : LaurentSeries (Polynomial K)) (ℓ : ℕ) (hDegree : ∀ k : ℕ, (s.coeff k).natDegree ≤ ℓ)
    (hCoeff : ∀ k t : ℕ,
      ((fourierLogBlockEquiv (a : K) haK s).coeff (k : ℤ)).coeff t =
        (∑ i, ordinaryLaurentExpansion (ρ i) *
          ((laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z.val) *
            (C t).map (algebraMap K S)) i j).coeff ((n : ℤ) * (k : ℤ) + m))
    (T : K[X]) (hT : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X]) (M : Matrix ι ι K) (hM : IsNilpotent M)
    (hZ : let V := (ofPowerSeries ℤ K).mapMatrix Z.val
      algebraMap K[X] S T • (V.map laurentEuler + V * (HahnSeries.C : K →+* S).mapMatrix M) =
        (algebraMap K[X] S).mapMatrix U * V) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad, ¬ finitePlaceRationalPrime v ∣ a.den →
      0 < numberFieldFourierSourceRadius n Z v ∧ numberFieldFourierSourceRadius n Z v ≤ 1 ∧
      (∀ t, numberFieldFourierSourceRadius n Z v ≤
        powerSeriesRadius (PowerSeries.mk fun k => finitePlacePadicEmbedding v ((s.coeff (k : ℤ)).coeff t))) ∧
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
        (numberFieldFourierSourceRadius n Z v) ≤
        ((n * ((d + 1) * ((d + 1) * (d + 1))) : ℕ) : ℝ) * numberFieldConnectionDefect (T * X) U v := by
  classical
  let V := Units.map (ofPowerSeries ℤ K).mapMatrix.toMonoidHom Z
  have hChar : M.charpoly = X ^ Fintype.card ι :=
    sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (M.isNilpotent_charpoly_sub_pow_of_isNilpotent hM))
  have hSplit : M.charpoly.Splits (RingHom.id K) := by rw [hChar]; exact splits_X_pow _ _
  have hRat : ∀ x ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = x := by
    intro x hx
    rw [hChar, roots_X_pow] at hx
    have h : x = 0 := by simpa using hx
    exact ⟨0, by simp [h]⟩
  let degree := max (T * X).natDegree ((Finset.univ : Finset (ι × ι)).sup fun ij => (U ij.1 ij.2).natDegree)
  have hUDeg (i j : ι) : (U i j).natDegree ≤ degree :=
    (Finset.le_sup (f := fun ij : ι × ι => (U ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))).trans
      (le_max_right _ _)
  obtain ⟨badEuler, hEuler⟩ := exists_finitePlace_laurent_euler_radius_comparison T hT U degree
    (le_max_left _ _) hUDeg V M hZ hSplit hRat
  obtain ⟨badFourier, hFourier⟩ := exists_le_radius_source_of_fourierFrame ρ L Z.val C j hn m a ha haK s ℓ
    hDegree hCoeff
  refine ⟨badEuler ∪ badFourier, fun v hv hDen => ?_⟩
  have hvEuler : v ∉ badEuler := fun h => hv (Finset.mem_union_left _ h)
  have hvFourier : v ∉ badFourier := fun h => hv (Finset.mem_union_right _ h)
  obtain ⟨hPos, _, hCompare, _⟩ := hEuler v hvEuler
  let R := ENNReal.ofReal (numberFieldLaurentOrdinaryRadius V v)
  have hR : 0 < R := ENNReal.ofReal_pos.mpr hPos
  have hBound : R ≤ 1 :=
    ENNReal.ofReal_toReal_le.trans (min_le_left _ _)
  letI : Fact (finitePlaceRationalPrime v).Prime := ⟨finitePlaceRationalPrime_prime v⟩
  have hπ := padicFactorialRadius_pos (finitePlaceRationalPrime v)
  have hπ₁ : padicFactorialRadius (finitePlaceRationalPrime v) ≤ 1 := by
    unfold padicFactorialRadius
    have hp := finitePlaceRationalPrime_prime v
    exact NNReal.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le)
      (neg_nonpos.mpr (one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.one_le))))
  refine ⟨ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hπ.ne') (pow_ne_zero n hR.ne'), ?_,
    hFourier v hvFourier hDen R hBound
      (fun i j => le_powerSeriesRadius_of_numberFieldLaurentOrdinaryRadius Z v i j), ?_⟩
  · have hπ' : (padicFactorialRadius (finitePlaceRationalPrime v) : ℝ≥0∞) ≤ 1 := by exact_mod_cast hπ₁
    exact (mul_le_mul' hπ' (pow_le_one₀ (zero_le _) hBound)).trans_eq (one_mul 1)
  · have hDefect := fourierOrdinaryRadiusDefect_le_of_radius_pow
      hπ hR hBound n (le_rfl : numberFieldFourierSourceRadius n Z v ≤ _)
    rw [show R.toReal = numberFieldLaurentOrdinaryRadius V v from ENNReal.toReal_ofReal hPos.le] at hDefect
    calc
      _ ≤ (n : ℝ) * numberFieldLaurentOrdinaryDefect V v := hDefect
      _ ≤ _ := (mul_le_mul_of_nonneg_left hCompare (Nat.cast_nonneg n)).trans_eq (by push_cast; ring)

end EValuesFactorization
