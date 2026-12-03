import EValuesFactorization.NumberFieldCoefficientDenominators
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! Common denominators for the coefficients of a Laurent Frobenius frame. -/

noncomputable section

open NumberField Filter Finset
open scoped LaurentSeries Polynomial Asymptotics Classical PowerSeries NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] {d : ℕ}

/-- A coefficient of a Laurent frame or its inverse at degree `s + m`. -/
def laurentUnitCoeff (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ)
    (m : ℕ) (u : Bool × Fin d × Fin d) : K :=
  let Z : Matrix (Fin d) (Fin d) K⸨X⸩ := ↑(if u.1 then Y⁻¹ else Y)
  (Z u.2.1 u.2.2).coeff (s + (m : ℤ))

variable [NumberField K]

@[simp]
theorem finitePlaceLaurentUnit_laurentUnitCoeff (v : FinitePlace K)
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ) (m : ℕ)
    (u : Bool × Fin d × Fin d) :
    laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u =
      finitePlacePadicEmbedding v (laurentUnitCoeff Y s m u) := by
  rcases u with ⟨b, i, j⟩
  cases b <;> simp [laurentUnitCoeff]

set_option maxHeartbeats 1100000 in
/-- A positive centered radius gives a common exponential bound for the
coefficients at a fixed exceptional place. -/
theorem exists_finitePlace_laurent_coeff_exponential_bound
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ) (v : FinitePlace K)
    (hPos : 0 < numberFieldLaurentOrdinaryRadius Y v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n m, m ≤ n → ∀ u,
      ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤ Real.exp ((n + 1 : ℝ) * B) := by
  let L := FinitePlacePadicCompletion v
  let Z := finitePlaceLaurentUnit v Y
  let Z₁ : Matrix (Fin d) (Fin d) L⸨X⸩ := Z
  let Z₂ : Matrix (Fin d) (Fin d) L⸨X⸩ := ↑Z⁻¹
  let R : ℝ≥0∞ := min 1 (min (matrixLaurentRadius Z₁) (matrixLaurentRadius Z₂))
  have hR : 0 < R.toReal := hPos
  have hRfin : R ≠ ⊤ := ((min_le_left (1 : ℝ≥0∞) _).trans_lt ENNReal.one_lt_top).ne
  let ρ := R.toNNReal / 2
  have hρ : 0 < ρ :=
    half_pos (show 0 < R.toNNReal from NNReal.coe_pos.mp hR)
  have hLt : (ρ : ℝ≥0∞) < R := by
    rw [← ENNReal.coe_toNNReal hRfin]
    exact_mod_cast (half_lt_self (NNReal.coe_pos.mp hR))
  have hEntry (W : Matrix (Fin d) (Fin d) L⸨X⸩) (hW : R ≤ matrixLaurentRadius W)
      (i j : Fin d) : R ≤ powerSeriesRadius (laurentPowerTail (W i j) s) := by
    rw [powerSeriesRadius_laurentPowerTail _ s 0]
    exact hW.trans ((iInf_le _ i).trans (iInf_le _ j))
  let a := laurentUnitCoeff Z s
  let P (u : Bool × Fin d × Fin d) := FormalMultilinearSeries.ofScalars L (fun n => a n u)
  have hP (u : Bool × Fin d × Fin d) : R ≤ (P u).radius := by
    rcases u with ⟨b, i, j⟩
    cases b
    · have h := hEntry Z₁ ((min_le_right _ _).trans (min_le_left _ _)) i j
      change R ≤ (FormalMultilinearSeries.ofScalars L
        (fun n => PowerSeries.coeff L n (laurentPowerTail (Z₁ i j) s))).radius at h
      simpa only [P, a, laurentUnitCoeff, Bool.false_eq_true, if_false,
        laurentPowerTail, PowerSeries.coeff_mk, Z₁] using h
    · have h := hEntry Z₂ ((min_le_right _ _).trans (min_le_right _ _)) i j
      change R ≤ (FormalMultilinearSeries.ofScalars L
        (fun n => PowerSeries.coeff L n (laurentPowerTail (Z₂ i j) s))).radius at h
      simpa only [P, a, laurentUnitCoeff, if_true,
        laurentPowerTail, PowerSeries.coeff_mk, Z₂] using h
  have hEach (u : Bool × Fin d × Fin d) :
      ∃ C : ℝ≥0, ∀ m, ‖a m u‖ * (ρ : ℝ) ^ m ≤ C := by
    obtain ⟨C, _, hC⟩ := (P u).nnnorm_mul_pow_le_of_lt_radius (hLt.trans_le (hP u))
    refine ⟨C, fun m => ?_⟩
    have h := NNReal.coe_le_coe.mpr (hC m)
    have hNorm : ‖P u m‖ = ‖a m u‖ := FormalMultilinearSeries.ofScalars_norm L _ _
    simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, hNorm] using h
  choose C hC using hEach
  let maxC : ℝ≥0 := (univ : Finset (Bool × Fin d × Fin d)).sup C
  let A : ℝ := max 1 (max (maxC : ℝ) (ρ : ℝ)⁻¹)
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨Real.log A, Real.log_nonneg hA, fun n m hm u => ?_⟩
  have hCbound : (C u : ℝ) ≤ A :=
    (NNReal.coe_le_coe.mpr (show C u ≤ maxC from le_sup (f := C) (mem_univ u))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hRbound : (ρ : ℝ)⁻¹ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hρpos : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr hρ
  calc
    ‖a m u‖ ≤ (C u : ℝ) * ((ρ : ℝ)⁻¹) ^ m := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hρpos _)).mpr (hC u m)
    _ ≤ A * A ^ m := mul_le_mul hCbound (pow_le_pow_left₀ (inv_nonneg.mpr hρpos.le) hRbound _)
      (by positivity) hApos.le
    _ ≤ A ^ (n + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀ hA (Nat.succ_le_succ hm)
    _ = Real.exp ((n + 1 : ℝ) * Real.log A) := by
      rw [← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log hApos]

/-- Ordinary local coefficient estimates for the Laurent frame and its
inverse give the strict and broad common denominator bounds with respect
to the actual generic defect budget, using the comparison off a finite set. -/
theorem numberField_laurent_denominator_of_local_bounds
    (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X])
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (s : ℤ)
    (hCompare : ∃ (bad : Finset (FinitePlace K)) (C : ℝ), 0 ≤ C ∧ ∀ v ∉ bad,
      numberFieldLaurentOrdinaryDefect Y v ≤ C * numberFieldConnectionDefect T U v)
    (exceptional : Finset (FinitePlace K))
    (A : ℕ) (hA : 0 < A) (γ κ : ℝ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hGood : ∀ n v, v ∉ exceptional → finitePlaceRationalPrime v ≤ A * (n + 1) →
      ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤
        Real.exp (γ * (n + 1 : ℝ) * numberFieldLaurentOrdinaryDefect Y v +
          κ * ((1 + (Nat.log (finitePlaceRationalPrime v) (A * (n + 1)) : ℝ)) *
            Real.log (finitePlaceRationalPrime v : ℝ))))
    (hOutside : ∀ n v, v ∉ exceptional → A * (n + 1) < finitePlaceRationalPrime v →
      ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤ 1)
    (hBad : ∀ v ∈ exceptional, ∃ B : ℝ, 0 ≤ B ∧
      ∀ n m, m ≤ n → ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤
        Real.exp ((n + 1 : ℝ) * B)) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect T U v
    ∃ denom : ℕ → ℕ, (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  classical
  let ordinary := numberFieldLaurentOrdinaryDefect Y
  let generic := numberFieldConnectionDefect T U
  have hOrd (v : FinitePlace K) : 0 ≤ ordinary v := radiusDefect_nonneg 1 _
  have hGen (v : FinitePlace K) : 0 ≤ generic v := radiusDefect_nonneg 1 _
  have hCoefficient := numberField_coefficient_denominator_of_local_bounds
    (laurentUnitCoeff Y s) exceptional ordinary hOrd A hA γ κ hγ hκ
    (by simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using hGood)
    (by simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using hOutside)
    (by simpa only [finitePlaceLaurentUnit_laurentUnitCoeff] using hBad)
  obtain ⟨denom, hPos, hIntegral, hStrict, hBroad⟩ := hCoefficient
  obtain ⟨bad, C, hC, hComparison⟩ := hCompare
  let places := finitePlacesUpTo (numberFieldPrimeFiber K)
  refine ⟨denom, hPos, hIntegral, fun h => ?_, fun h => ?_⟩
  · exact hStrict (bounded_defectBudget_of_comparison bad generic ordinary C hC hGen hOrd hComparison places h)
  · exact hBroad (littleO_defectBudget_of_comparison bad generic ordinary C hC hGen hOrd hComparison places h)

end EValuesFactorization
