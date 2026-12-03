import EValuesFactorization.FormalLaurentERealization
import EValuesFactorization.FormalLaurentScalarODE
import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.RationalFourierOrdinaryCoordinate
import Stage26StrictEFiniteCoefficientField

/-! Arithmetic power-series prefixes of the given Laurent entries produce
actual Laurent E-functions, retaining their prescribed formal expansions. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE HahnSeries
open scoped LaurentSeries WideE

local notation "k₀" => WideE.AlgebraicComplex

variable {K : Type*} [Field K]

/-- Coefficients of the entire numerator after multiplying by the coordinate
to the specified nonnegative power, in factorial normalization. -/
def shiftedLaurentFactorialCoefficients (e : K →+* k₀) (n : ℕ) (f : LaurentSeries K) : ℕ → k₀ :=
  fun j => e ((j.factorial : K) * f.coeff ((j : ℤ) - (n : ℤ)))

private theorem shiftedLaurent_powerSeries (n : ℕ) (f : LaurentSeries K)
    (hFloor : -(n : ℤ) ≤ f.order) :
    ofPowerSeries ℤ K (PowerSeries.mk (fun j => f.coeff ((j : ℤ) - (n : ℤ)))) =
      single (n : ℤ) (1 : K) * f := by
  ext j
  conv_rhs => rw [show j = (j - n) + n by omega]
  rw [coeff_single_mul_add, one_mul]
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  · rw [powerSeries_laurent_coeff_neg _ _ (by omega)]
    exact (HahnSeries.coeff_eq_zero_of_lt_order (show j - n < f.order by omega)).symm

private theorem shiftedLaurent_mem_span
    (W : Submodule (RatFunc K) (LaurentSeries K))
    (f : LaurentSeries K) (hf : f ∈ W) (n : ℕ) (hFloor : -(n : ℤ) ≤ f.order) :
    ofPowerSeries ℤ K (PowerSeries.mk (fun j => f.coeff ((j : ℤ) - (n : ℤ)))) ∈ W := by
  rw [shiftedLaurent_powerSeries n f hFloor, ← ordinaryLaurentExpansion_X_pow]
  exact W.smul_mem ((RatFunc.X : RatFunc K) ^ n) hf

private theorem arithmeticLaurentFormalData
    (e : K →+* k₀) (W : Submodule (RatFunc K) (LaurentSeries K))
    [FiniteDimensional (RatFunc K) W]
    (hW : ∀ x ∈ W, laurentOrdinaryDerivation x ∈ W)
    (f : LaurentSeries K) (hf : f ∈ W) (n : ℕ) (hFloor : -(n : ℤ) ≤ f.order) :
    let a := shiftedLaurentFactorialCoefficients e n f
    HasFormalFactorialODE a ∧ factorialLaurentSeries n a = laurentSeriesMap e f := by
  let g : PowerSeries K := PowerSeries.mk (fun j => f.coeff ((j : ℤ) - (n : ℤ)))
  have hShift := shiftedLaurent_powerSeries n f hFloor
  have hg : ofPowerSeries ℤ K g ∈ W := shiftedLaurent_mem_span W f hf n hFloor
  obtain ⟨m, p, hp, hODE⟩ := exists_formalScalarODE_of_laurentDifferentialSpan W hW g hg
  have h := hasFormalFactorialODE_of_powerSeries e g m p hp hODE
  refine ⟨?_, ?_⟩
  · simpa only [shiftedLaurentFactorialCoefficients, g, PowerSeries.coeff_mk] using h
  · have hP : PowerSeries.mk (fun j => shiftedLaurentFactorialCoefficients e n f j /
        (j.factorial : k₀)) = PowerSeries.map e g := by
      apply PowerSeries.ext
      intro j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map]
      change shiftedLaurentFactorialCoefficients e n f j / (j.factorial : k₀) =
        e (PowerSeries.coeff K j (PowerSeries.mk _))
      rw [PowerSeries.coeff_mk, shiftedLaurentFactorialCoefficients, map_mul, map_natCast, mul_comm,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]
    rw [factorialLaurentSeries, hP, ← laurentSeriesMap_ofPowerSeries, show ofPowerSeries ℤ K g = _ from hShift,
      map_mul, laurentSeriesMap_single, map_one e, ← mul_assoc, single_mul_single,
      neg_add_cancel, one_mul, single_zero_one, one_mul]

/-- Strict arithmetic of the shifted Laurent coefficients and a rational
differential span realize the given series in the actual strict ring. -/
theorem exists_strictLaurentEFunction_of_laurentSpan
    (e : K →+* k₀) (W : Submodule (RatFunc K) (LaurentSeries K))
    [FiniteDimensional (RatFunc K) W]
    (hW : ∀ x ∈ W, laurentOrdinaryDerivation x ∈ W)
    (f : LaurentSeries K) (hf : f ∈ W) (n : ℕ) (hFloor : -(n : ℤ) ≤ f.order)
    (hArithmetic : HasStrictEArithmetic (shiftedLaurentFactorialCoefficients e n f)) :
    ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = laurentSeriesMap e f := by
  obtain ⟨hODE, hSeries⟩ := arithmeticLaurentFormalData e W hW f hf n hFloor
  rw [← hSeries]
  exact exists_strictLaurentEFunction_of_formal n _ hArithmetic hODE

/-- Wide arithmetic of the shifted Laurent coefficients realizes the same
formal series in the actual wide ring. -/
theorem exists_wideLaurentEFunction_of_laurentSpan
    (e : K →+* k₀) (W : Submodule (RatFunc K) (LaurentSeries K))
    [FiniteDimensional (RatFunc K) W]
    (hW : ∀ x ∈ W, laurentOrdinaryDerivation x ∈ W)
    (f : LaurentSeries K) (hf : f ∈ W) (n : ℕ) (hFloor : -(n : ℤ) ≤ f.order)
    (hArithmetic : HasWideEArithmetic (shiftedLaurentFactorialCoefficients e n f)) :
    ∃ u : (⊤ : Subalgebra (LaurentPolynomial k₀) WidePunctured),
      wideLaurentTaylor u.val = laurentSeriesMap e f := by
  obtain ⟨hODE, hSeries⟩ := arithmeticLaurentFormalData e W hW f hf n hFloor
  rw [← hSeries]
  exact exists_wideLaurentEFunction_of_formal n _ hArithmetic hODE

/-- A finite family in a rational differential span over the algebraic
numbers admits a common number field for every Laurent coefficient. -/
theorem exists_finiteCoefficientField_of_laurentDifferentialSpan
    [CharZero K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type*} [Finite ι] (W : Submodule (RatFunc K) (LaurentSeries K))
    [FiniteDimensional (RatFunc K) W] (hW : ∀ x ∈ W, laurentOrdinaryDerivation x ∈ W)
    (f : ι → LaurentSeries K) (hf : ∀ i, f i ∈ W) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ ∀ i j, (f i).coeff j ∈ F := by
  have hField (i : ι) : ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∀ j, (f i).coeff j ∈ F := by
    let n := (-(f i).order).toNat
    have hFloor : -(n : ℤ) ≤ (f i).order := by dsimp [n]; omega
    let g : PowerSeries K := PowerSeries.mk (fun j => (f i).coeff ((j : ℤ) - (n : ℤ)))
    obtain ⟨m, p, hp, hODE⟩ := exists_formalScalarODE_of_laurentDifferentialSpan W hW g
      (shiftedLaurent_mem_span W (f i) (hf i) n hFloor)
    obtain ⟨F, hF, hg, _⟩ := stage26_formal_ode_finite_coefficient_field m p g hp hODE
    refine ⟨F, hF, fun j => ?_⟩
    by_cases hj : -(n : ℤ) ≤ j
    · let q := (j + n).toNat
      have hq : (q : ℤ) - n = j := by dsimp [q]; omega
      simpa only [g, PowerSeries.coeff_mk, hq] using hg q
    · rw [coeff_eq_zero_of_lt_order (show j < (f i).order by omega)]
      exact F.zero_mem
  choose F hF hCoeff using hField
  letI (i : ι) : FiniteDimensional ℚ (F i) := hF i
  refine ⟨⨆ i, F i, inferInstance, fun i j => ?_⟩
  exact (le_iSup F i) (hCoeff i j)

/-- Restriction of Laurent coefficients to a common field keeps the exact
Laurent series under the inclusion. -/
theorem exists_laurentSeries_over_coefficientField [Algebra ℚ K]
    (F : IntermediateField ℚ K) (f : LaurentSeries K) (hf : ∀ j, f.coeff j ∈ F) :
    ∃ g : LaurentSeries F, laurentSeriesMap F.val.toRingHom g = f := by
  let g : LaurentSeries F :=
    { coeff := fun j => ⟨f.coeff j, hf j⟩
      isPWO_support' := f.isPWO_support'.mono (fun j hj => by
        intro hz
        exact hj (Subtype.ext hz)) }
  exact ⟨g, HahnSeries.ext rfl⟩

end EValuesFactorization
