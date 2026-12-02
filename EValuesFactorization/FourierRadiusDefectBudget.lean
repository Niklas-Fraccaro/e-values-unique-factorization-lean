import EValuesFactorization.LaurentRegularSingularRadius
import EValuesFactorization.RadiusDefect

/-! From the ordinary Fourier radius to the strict and broad Bombieri radius budgets. -/

noncomputable section

open Filter HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries ENNReal NNReal Asymptotics

namespace EValuesFactorization

/-- The unit-capped radius of an ordinary Laurent expansion after the Fourier radius rescaling. -/
def cappedFourierOrdinaryRadius (π : ℝ≥0) (r : ℝ≥0∞) : ℝ≥0∞ := min 1 (r / (π : ℝ≥0∞))

/-- The local defect at a positive ordinary radius, allowing infinite radii. -/
def fourierOrdinaryRadiusDefect (π : ℝ≥0) (r : ℝ≥0∞) : ℝ :=
  Real.log (1 / (cappedFourierOrdinaryRadius π r).toReal)

private theorem cappedFourierOrdinaryRadius_pos (π : ℝ≥0) {r : ℝ≥0∞} (hr : 0 < r) :
    0 < (cappedFourierOrdinaryRadius π r).toReal := by
  apply ENNReal.toReal_pos
  · exact (lt_min zero_lt_one (ENNReal.div_pos hr.ne' ENNReal.coe_ne_top)).ne'
  · exact ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)

private theorem cappedFourierOrdinaryRadius_toReal_le_one (π : ℝ≥0) (r : ℝ≥0∞) :
    (cappedFourierOrdinaryRadius π r).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
    (show cappedFourierOrdinaryRadius π r ≤ 1 from min_le_left _ _)

/-- The defect of the capped Fourier radius is always nonnegative at positive radii. -/
theorem fourierOrdinaryRadiusDefect_nonneg (π : ℝ≥0) {r : ℝ≥0∞} (hr : 0 < r) :
    0 ≤ fourierOrdinaryRadiusDefect π r :=
  Real.log_nonneg ((one_le_div (cappedFourierOrdinaryRadius_pos π hr)).mpr
    (cappedFourierOrdinaryRadius_toReal_le_one π r))

/-- At finite positive radii this is the paper's `log⁺(π/r)` defect. -/
theorem fourierOrdinaryRadiusDefect_ofReal {π : ℝ≥0} (hπ : 0 < π) {r : ℝ} (hr : 0 < r) :
    fourierOrdinaryRadiusDefect π (ENNReal.ofReal r) = radiusDefect π r := by
  have hπ' : 0 < (π : ℝ) := hπ
  have hNe : ENNReal.ofReal r / (π : ℝ≥0∞) ≠ ⊤ := by
    rw [ENNReal.div_eq_inv_mul]
    apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
    rw [ne_eq, ENNReal.inv_eq_top]
    exact ENNReal.coe_ne_zero.mpr hπ.ne'
  rw [fourierOrdinaryRadiusDefect, cappedFourierOrdinaryRadius,
    ENNReal.toReal_min ENNReal.one_ne_top hNe, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, radiusDefect]
  by_cases h : r ≤ (π : ℝ)
  · rw [min_eq_right ((div_le_one hπ').mpr h), one_div_div]
    exact (max_eq_right (Real.log_nonneg ((one_le_div hr).mpr h))).symm
  · have h' := (le_of_not_ge h : (π : ℝ) ≤ r)
    rw [min_eq_left ((one_le_div hπ').mpr h'), div_one, Real.log_one,
      max_eq_left (Real.log_nonpos (by positivity) ((div_le_one hr).mpr h'))]

/-- Passing from ordinary G coefficients to factorial-normalized E coefficients
preserves the local defect after changing its reference radius to the factorial factor. -/
theorem fourierOrdinaryRadiusDefect_factorial_normalization (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] (a : ℕ → K) :
    fourierOrdinaryRadiusDefect (padicFactorialRadius p)
      (FormalMultilinearSeries.ofScalars K (fun n => a n / (n.factorial : K))).radius =
    fourierOrdinaryRadiusDefect 1 (FormalMultilinearSeries.ofScalars K a).radius := by
  simp only [fourierOrdinaryRadiusDefect, cappedFourierOrdinaryRadius,
    radius_factorial_normalization_padic p K a, ENNReal.coe_one, div_one]
  rw [mul_comm (padicFactorialRadius p : ℝ≥0∞), ENNReal.mul_div_cancel_right
    (ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne') ENNReal.coe_ne_top]

section LocalComparison

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] {d : ℕ}

/-- A lower bound on the ordinary Fourier radius gives the unit-Gauss upper defect
estimate for the actual Laurent reduction of the transformed system. -/
theorem log_fourier_generic_radius_defect_le_of_laurent_radius
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x)
    (V : Matrix (Fin d) (Fin d) K⸨X⸩) (hDet : V.det ≠ 0)
    (hV : algebraMap K[X] K⸨X⸩ T • V.map laurentEuler =
      single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * V) -
        algebraMap K[X] K⸨X⸩ T • (V * (algebraMap K K⸨X⸩).mapMatrix M))
    {r : ℝ≥0∞} (hr : 0 < r)
    (hFourierRadius : r / (padicFactorialRadius p : ℝ≥0∞) ≤ matrixLaurentRadius V) :
    let Rgen := (gaussPointMatrixCappedRadius T U 0).toReal
    0 < Rgen ∧ Real.log (1 / Rgen) ≤ (1 + (D : ℝ)) *
      fourierOrdinaryRadiusDefect (padicFactorialRadius p) r := by
  let Rord := (cappedFourierOrdinaryRadius (padicFactorialRadius p) r).toReal
  have hOrd : 0 < Rord := cappedFourierOrdinaryRadius_pos _ hr
  have hOrdLe : Real.log Rord ≤ 0 := Real.log_nonpos hOrd.le
    (cappedFourierOrdinaryRadius_toReal_le_one _ _)
  have hRadius : ENNReal.ofReal Rord ≤ matrixLaurentRadius V :=
    (ENNReal.ofReal_toReal_le.trans (min_le_right _ _)).trans hFourierRadius
  simpa only [Real.exp_zero, fourierOrdinaryRadiusDefect] using
    log_ordinary_generic_matrix_radius_defect_le_of_regularSingular_laurent p T hT U D
      hTDegree hUDegree M hSplit hRoots V hDet hV hOrd hOrdLe hRadius

/-- A Laurent Fourier prefactor given by the coefficient formula of one rational
exponent block satisfies the unit-Gauss upper defect estimate. The input radius may
be the minimum of the original prefactor and its inverse. -/
theorem log_fourier_generic_radius_defect_le_of_laurent_block
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x)
    (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den)
    (N : Matrix (Fin d) (Fin d) K) (h : ℕ) (hN : N ^ h = 0)
    (Y V : Matrix (Fin d) (Fin d) K⸨X⸩) (hDet : V.det ≠ 0)
    (hFourier : ∀ n : ℕ, V.map (fun f => f.coeff (n : ℤ)) =
      Y.map (fun f => f.coeff (n : ℤ)) *
        aeval (N + ((a : K) + 1) • 1) (ascPochhammer K n))
    (hV : algebraMap K[X] K⸨X⸩ T • V.map laurentEuler =
      single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * V) -
        algebraMap K[X] K⸨X⸩ T • (V * (algebraMap K K⸨X⸩).mapMatrix M))
    {r : ℝ≥0∞} (hr : 0 < r) (hR : r ≤ matrixLaurentRadius Y) :
    let Rgen := (gaussPointMatrixCappedRadius T U 0).toReal
    0 < Rgen ∧ Real.log (1 / Rgen) ≤ (1 + (D : ℝ)) *
      fourierOrdinaryRadiusDefect (padicFactorialRadius p) r := by
  apply log_fourier_generic_radius_defect_le_of_laurent_radius p T hT U D hTDegree hUDegree
    M hSplit hRoots V hDet hV hr
  exact (ENNReal.div_le_div_right hR _).trans
    (matrixLaurentRadius_le_fourierPochhammer p a ha hDen N h hN Y V hFourier)

end LocalComparison

section SummedComparison

variable {ι : Type*} (exceptional : Finset ι) (places : ℕ → Finset ι)
  (π : ι → ℝ≥0) (r : ι → ℝ≥0∞) (Rgen : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
  (hr : ∀ v, 0 < r v)
  (hComparison : ∀ v ∉ exceptional,
    Real.log (1 / Rgen v) ≤ C * fourierOrdinaryRadiusDefect (π v) (r v))

include hC hr hComparison in
private theorem generic_defect_le_fourier_defect (v : ι) (hv : v ∉ exceptional) :
    radiusDefect 1 (Rgen v) ≤ C * fourierOrdinaryRadiusDefect (π v) (r v) :=
  max_le (mul_nonneg hC (fourierOrdinaryRadiusDefect_nonneg _ (hr v))) (hComparison v hv)

variable [DecidableEq ι]

include hC hr hComparison in
/-- The strict radius defect budget for Laurent data implies the bounded sum of
generic defects at the unit Gauss radius, allowing finitely many exceptional places. -/
theorem bounded_bombieriBudget_of_fourier
    (hBound : ∃ A : ℝ, ∀ n, (∑ v ∈ places n, fourierOrdinaryRadiusDefect (π v) (r v)) ≤ A) :
    ∃ B : ℝ, ∀ n, (∑ v ∈ places n, radiusDefect 1 (Rgen v)) ≤ B :=
  bounded_defectBudget_of_comparison exceptional _ _ C hC
    (fun v => fourierOrdinaryRadiusDefect_nonneg _ (hr v)) (fun v => radiusDefect_nonneg 1 (Rgen v))
    (generic_defect_le_fourier_defect exceptional π r Rgen C hC hr hComparison) places hBound

include hC hr hComparison in
/-- The broad radius defect budget for Laurent data implies sublogarithmic growth of
the summed generic defects at the unit Gauss radius, allowing the same finite exceptions. -/
theorem littleO_bombieriBudget_of_fourier
    (hBound : (fun n => ∑ v ∈ places n, fourierOrdinaryRadiusDefect (π v) (r v))
      =o[atTop] fun n => Real.log (n : ℝ)) :
    (fun n => ∑ v ∈ places n, radiusDefect 1 (Rgen v)) =o[atTop] fun n => Real.log (n : ℝ) :=
  littleO_defectBudget_of_comparison exceptional _ _ C hC
    (fun v => fourierOrdinaryRadiusDefect_nonneg _ (hr v)) (fun v => radiusDefect_nonneg 1 (Rgen v))
    (generic_defect_le_fourier_defect exceptional π r Rgen C hC hr hComparison) places hBound

end SummedComparison

end EValuesFactorization
