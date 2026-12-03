import EValuesFactorization.NumberFieldFourierSourceDefectFromFrame
import EValuesFactorization.NumberFieldPowerSeriesEulerDenominators
import EValuesFactorization.ChristolAverageConvergence

/-! A common raw radius for a finite family of source rows in the actual Fourier frame. -/

noncomputable section

open Filter HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal Asymptotics Classical

namespace EValuesFactorization

variable {K J : Type*} [Field K] [NumberField K] [Fintype J] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "PS" => PowerSeries K

/-- Every source mode in a finite family of extracted Fourier rows shares
a positive ordinary radius away from finitely many places. Its normalized
defect has the strict or broad budget of the original connection. -/
theorem exists_sourceLogFrame_radius_budget_of_normalizedFourierFrame
    (ρ : J → ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : (Matrix ι ι PS)ˣ)
    (C : ℕ → Matrix ι ι K) (j : J → ι) {n : ℕ} (hn : 0 < n) (m : J → ℤ)
    (a : J → ℚ) (ha : ∀ i (z : ℤ), a i ≠ (z : ℚ)) (haK : ∀ i (z : ℤ), (a i : K) ≠ (z : K))
    (hDen : ∀ i, (a i).den ∣ n)
    (s : J → LaurentSeries (Polynomial K)) (ell : J → ℕ)
    (hDegree : ∀ i (k : ℕ), ((s i).coeff k).natDegree ≤ ell i)
    (hCoeff : ∀ i (k t : ℕ),
      ((fourierLogBlockEquiv (a i : K) (haK i) (s i)).coeff (k : ℤ)).coeff t =
        (∑ l, ordinaryLaurentExpansion (ρ i l) *
          ((laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z.val) *
            (C t).map (algebraMap K S)) l (j i)).coeff ((n : ℤ) * (k : ℤ) + m i))
    (T : K[X]) (hT : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X]) (M : Matrix ι ι K) (hM : IsNilpotent M)
    (hZ : (T : PS) • (Z.val.map powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val)
    (T₀ : K[X]) (U₀ : Matrix ι ι K[X])
    (hCompare : ∀ v, numberFieldConnectionDefect (T * X) U v ≤ numberFieldConnectionDefect T₀ U₀ v) :
    ∃ (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞),
      (∀ v, 0 < R v ∧ R v ≤ 1) ∧
      (∀ v ∉ bad, ∀ i t, R v ≤ powerSeriesRadius
        (PowerSeries.mk fun k => finitePlacePadicEmbedding v (((s i).coeff (k : ℤ)).coeff t))) ∧
      (∀ v ∉ bad, fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v) ≤
        ((n * ((d + 1) * ((d + 1) * (d + 1))) : ℕ) : ℝ) * numberFieldConnectionDefect T₀ U₀ v) ∧
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        numberFieldConnectionDefect T₀ U₀ v
      let sourceBudget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
      ((∃ B, ∀ q, budget q ≤ B) → ∃ B, ∀ q, sourceBudget q ≤ B) ∧
      (budget =o[atTop] (fun n => Real.log (n : ℝ)) → sourceBudget =o[atTop] fun n => Real.log (n : ℝ)) := by
  classical
  have hLaurent := powerSeriesEulerLaurentUnit_equation T U Z M hZ
  choose badRows hRows using fun i => exists_sourceLogRadiusBudget_of_normalizedFourierFrame
    (ρ i) L Z C (j i) hn (m i) (a i) (ha i) (haK i) (s i) (ell i) (hDegree i) (hCoeff i)
    T hT U M hM hLaurent
  let badPrimes := finitePlacesUpTo (numberFieldPrimeFiber K) n
  let bad := (Finset.univ : Finset J).biUnion badRows ∪ badPrimes
  let π (v : FinitePlace K) := padicFactorialRadius (finitePlaceRationalPrime v)
  let raw := numberFieldFourierSourceRadius n Z
  let R (v : FinitePlace K) : ℝ≥0∞ := if v ∈ bad ∨ ¬ Nonempty J then (π v : ℝ≥0∞) else raw v
  have hπ (v : FinitePlace K) : 0 < π v :=
    padicFactorialRadius_pos (finitePlaceRationalPrime v)
  have hπ₁ (v : FinitePlace K) : (π v : ℝ≥0∞) ≤ 1 := by
    have h : π v ≤ 1 := (padicFactorialRadius_lt_one (finitePlaceRationalPrime v)).le
    exact_mod_cast h
  let bound := ((n * ((d + 1) * ((d + 1) * (d + 1))) : ℕ) : ℝ)
  have hData (v : FinitePlace K) (hv : v ∉ bad) (i : J) :
      0 < raw v ∧ raw v ≤ 1 ∧
      (∀ t, raw v ≤ powerSeriesRadius
        (PowerSeries.mk fun k => finitePlacePadicEmbedding v (((s i).coeff (k : ℤ)).coeff t))) ∧
      fourierOrdinaryRadiusDefect (π v) (raw v) ≤ bound * numberFieldConnectionDefect (T * X) U v := by
    have hRow := fun h : v ∈ badRows i =>
      hv (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
    have hTame : ¬ finitePlaceRationalPrime v ∣ n := by
      intro hDvd
      have hLe := Nat.le_of_dvd hn hDvd
      have hPrime : finitePlaceRationalPrime v ∈ rationalPrimesUpTo n :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hLe), finitePlaceRationalPrime_prime v⟩
      have hFiber := (mem_numberFieldPrimeFiber_iff (finitePlaceRationalPrime v) v).mpr rfl
      exact hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨finitePlaceRationalPrime v, hPrime, hFiber⟩))
    exact hRows i v hRow (fun h => hTame (h.trans (hDen i)))
  have hR (v : FinitePlace K) : 0 < R v ∧ R v ≤ 1 := by
    by_cases hv : v ∈ bad ∨ ¬ Nonempty J
    · rw [show R v = (π v : ℝ≥0∞) from if_pos hv]
      exact ⟨by exact_mod_cast hπ v, hπ₁ v⟩
    · rw [show R v = raw v from if_neg hv]
      have h := hData v (not_or.mp hv).1 (Classical.choice (not_not.mp (not_or.mp hv).2))
      exact ⟨h.1, h.2.1⟩
  have hRadii (v : FinitePlace K) (hv : v ∉ bad) (i : J) (t : ℕ) :
      R v ≤ powerSeriesRadius
        (PowerSeries.mk fun k => finitePlacePadicEmbedding v (((s i).coeff (k : ℤ)).coeff t)) := by
    rw [show R v = raw v from if_neg (not_or.mpr ⟨hv, not_not.mpr ⟨i⟩⟩)]
    exact (hData v hv i).2.2.1 t
  let sourceDefect (v : FinitePlace K) := fourierOrdinaryRadiusDefect (π v) (R v)
  have hDefect (v : FinitePlace K) (hv : v ∉ bad) :
      sourceDefect v ≤ bound * numberFieldConnectionDefect T₀ U₀ v := by
    by_cases hJ : Nonempty J
    · change fourierOrdinaryRadiusDefect (π v) (R v) ≤ _
      rw [show R v = raw v from if_neg (not_or.mpr ⟨hv, not_not.mpr hJ⟩)]
      exact (hData v hv (Classical.choice hJ)).2.2.2.trans
        (mul_le_mul_of_nonneg_left (hCompare v) (by positivity))
    · change fourierOrdinaryRadiusDefect (π v) (R v) ≤ _
      rw [show R v = (π v : ℝ≥0∞) from if_pos (Or.inr hJ), fourierOrdinaryRadiusDefect,
        cappedFourierOrdinaryRadius, ENNReal.div_self (ENNReal.coe_ne_zero.mpr (hπ v).ne')
          ENNReal.coe_ne_top, min_self, ENNReal.toReal_one, div_one, Real.log_one]
      exact mul_nonneg (by positivity) (radiusDefect_nonneg 1 _)
  refine ⟨bad, R, hR, hRadii, hDefect, ?_, ?_⟩
  · exact bounded_defectBudget_of_comparison bad (numberFieldConnectionDefect T₀ U₀) sourceDefect
      bound (by positivity) (fun _ => radiusDefect_nonneg 1 _)
      (fun v => fourierOrdinaryRadiusDefect_nonneg (π v) (hR v).1) hDefect
      (finitePlacesUpTo (numberFieldPrimeFiber K))
  · exact littleO_defectBudget_of_comparison bad (numberFieldConnectionDefect T₀ U₀) sourceDefect
      bound (by positivity) (fun _ => radiusDefect_nonneg 1 _)
      (fun v => fourierOrdinaryRadiusDefect_nonneg (π v) (hR v).1) hDefect
      (finitePlacesUpTo (numberFieldPrimeFiber K))

end EValuesFactorization
