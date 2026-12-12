import EValuesFactorization.LaurentNumeratorBudget
import EValuesFactorization.FormalLaurentERealization
import EValuesFactorization.FourierRadiusCommonBudget
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! Common radius bounds for finite families of Laurent E-functions. -/

noncomputable section

open Filter HahnSeries NumberField StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal Asymptotics Classical

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex

set_option synthInstance.maxHeartbeats 85000 in
private theorem numerator_of_widePunctured {u : WidePunctured} {f : ℂ → ℂ}
    (hf : IsWideEFunction f) (m : ℕ) (hNum : ∀ z : ℂˣ, u.val z = f z / (z : ℂ) ^ m) :
    u = (LaurentPolynomial.T (-(m : ℤ)) : LaurentPolynomial κ) • restrictWide hf := by
  apply Subtype.ext
  funext z
  change u.val z = puncturedEvaluation z ((LaurentPolynomial.T (-(m : ℤ)) : LaurentPolynomial κ) • restrictWide hf)
  rw [puncturedEvaluation_smul, LaurentPolynomial.eval₂_T, zpow_neg, Units.val_inv_eq_inv_val,
    zpow_natCast, Units.val_pow_eq_pow_val, puncturedEvaluation_apply, restrictWide_apply, hNum,
    div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 85000 in
private theorem numerator_factorialPoleLaurentTaylor {u : WidePunctured} {f : ℂ → ℂ}
    (hf : IsWideEFunction f) (m : ℕ) (hNum : ∀ z : ℂˣ, u.val z = f z / (z : ℂ) ^ m)
    (a : ℕ → κ) (ha : WideE.HasFactorialExpansion f a)
    (F : IntermediateField ℚ κ) (hF : ∀ n, a n ∈ F) :
    wideLaurentTaylor u = laurentSeriesMap F.val.toRingHom
      (factorialPoleLaurentSeries (ordinaryBorelFieldCoefficient F a hF) m) := by
  rw [numerator_of_widePunctured hf m hNum, Algebra.smul_def, map_mul, wideLaurentTaylor_restrictWide_factorial hf ha]
  change wideLaurentTaylor (puncturedLaurentEmbedding (LaurentPolynomial.T (-(m : ℤ)))) * _ = _
  rw [wideLaurentTaylor_laurentPolynomial,
    show laurentPolynomialToSeries (LaurentPolynomial.T (-(m : ℤ)) : LaurentPolynomial κ) =
      single (-(m : ℤ)) (1 : κ) from laurentPolynomialToSeries_single _ _, factorialPoleLaurentSeries,
    map_mul, laurentSeriesMap_single, show F.val.toRingHom (1 : F) = 1 from map_one F.val.toRingHom,
    laurentSeriesMap_ofPowerSeries]
  apply congrArg (fun p : PowerSeries κ => single (-(m : ℤ)) (1 : κ) * ofPowerSeries ℤ κ p)
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_div₀, map_natCast]
  rfl

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Reverse radius implication for any finite family of actual Laurent
E-functions. All members use one coefficient field; taking the minimum
of their radii preserves the strict and broad arithmetic bounds. -/
theorem exists_radiusBudget_of_finiteLaurentFamily {I : Type*} [Fintype I] (u : I → WidePunctured)
    (strict : Prop) (hStrict : strict → ∀ i, HasStrictNumerator (u i).val)
    (F₀ : IntermediateField ℚ κ) [NumberField F₀] :
    ∃ (F : IntermediateField ℚ κ) (hNF : NumberField F),
      letI : NumberField F := hNF
      F₀ ≤ F ∧ ∃ Y : I → LaurentSeries F,
        (∀ i, wideLaurentTaylor (u i) = laurentSeriesMap F.val.toRingHom (Y i)) ∧
        let R (i : I) (v : FinitePlace F) := powerSeriesRadius
          (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v) (Y i)) 0)
        let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
          fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
            ((Finset.univ : Finset I).inf fun i => R i v)
        (∀ i v, 0 < R i v) ∧
          (strict → ∃ B, ∀ q, budget q ≤ B) ∧ budget =o[atTop] fun n => Real.log (n : ℝ) := by
  classical
  have hNum (i : I) : ∃ f : ℂ → ℂ, IsWideEFunction f ∧
      ∃ m : ℕ, (∀ z : ℂˣ, (u i).val z = f z / (z : ℂ) ^ m) ∧ (strict → IsStrictEFunction f) := by
    by_cases h : strict
    · obtain ⟨f, hf, m, hm⟩ := hStrict h i
      exact ⟨f, isWideEFunction_of_strict hf, m, hm, fun _ => hf⟩
    · obtain ⟨f, hf, m, hm⟩ := (u i).property
      exact ⟨f, hf, m, hm, fun hs => (h hs).elim⟩
  choose f hf m hNum hS using hNum
  let J := {i : I // f i ≠ 0}
  have hA (j : J) : ∃ a : ℕ → κ, WideE.HasFactorialExpansion (f j.val) a ∧ Nonempty (BroadBorelCompanion a) :=
    exists_broadBorelCompanion (hf j.val) j.property
  choose a hExp hC using hA
  let C (j : J) := Classical.choice (hC j)
  let F := F₀ ⊔ ⨆ j : J, (C j).coefficientField
  letI (j : J) : NumberField (C j).coefficientField := (C j).numberField
  letI : NumberField F := NumberField.of_module_finite ℚ F
  have hF (j : J) : (C j).coefficientField ≤ F :=
    (le_iSup (fun j => (C j).coefficientField) j).trans le_sup_right
  let Y (i : I) : LaurentSeries F := if hi : f i ≠ 0 then
    factorialPoleLaurentSeries (ordinaryBorelFieldCoefficient F (a ⟨i, hi⟩)
      (fun n => hF ⟨i, hi⟩ ((C ⟨i, hi⟩).coefficients_mem n))) (m i) else 0
  have hTaylor (i : I) : wideLaurentTaylor (u i) = laurentSeriesMap F.val.toRingHom (Y i) := by
    by_cases hi : f i ≠ 0
    · rw [show Y i = _ from dif_pos hi]
      exact numerator_factorialPoleLaurentTaylor (hf i) (m i) (hNum i) (a ⟨i, hi⟩)
        (hExp ⟨i, hi⟩) F (fun n => hF ⟨i, hi⟩ ((C ⟨i, hi⟩).coefficients_mem n))
    · have hZero : u i = 0 := by
        apply Subtype.ext
        funext z
        change (u i).val z = 0
        rw [hNum i z, not_not.mp hi, Pi.zero_apply, zero_div]
      rw [show Y i = 0 from dif_neg hi, hZero, map_zero, map_zero]
  let R (i : I) (v : FinitePlace F) := powerSeriesRadius
    (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v) (Y i)) 0)
  let b (i : I) (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
    fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R i v)
  have hEach (i : I) : (∀ v, 0 < R i v) ∧ (strict → ∃ B, ∀ q, b i q ≤ B) ∧
      b i =o[atTop] fun n => Real.log (n : ℝ) := by
    by_cases hi : f i ≠ 0
    · let j : J := ⟨i, hi⟩
      have hAW : HasWideEArithmetic (a j) := by
        obtain ⟨a₀, hd, he, _, hAr, _⟩ := hf i
        exact ((hExp j).unique he hd).symm ▸ hAr
      have hAS (hs : strict) : HasStrictEArithmetic (a j) := by
        obtain ⟨a₀, hd, he, _, hAr⟩ := hS i hs
        exact ((hExp j).unique he hd).symm ▸ hAr
      have h := LaurentNumeratorBudget_of_BorelCompanion (C j) F (hF j) hAW (m i)
      have hRad (v : FinitePlace F) : R i v = _ := congrArg
        (fun s => powerSeriesRadius (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v) s) 0))
        (show Y i = _ from dif_pos hi)
      refine ⟨?_, fun hs => ?_, ?_⟩
      · intro v
        rw [hRad]
        exact h.1 v
      · simpa only [b, hRad] using h.2.1 (hAS hs)
      · simpa only [b, hRad] using h.2.2
    · have hRad (v : FinitePlace F) : R i v = ⊤ := by
        change powerSeriesRadius (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v) (Y i)) 0) = ⊤
        rw [show Y i = 0 from dif_neg hi, map_zero]
        have hTail : laurentPowerTail (0 : (FinitePlacePadicCompletion v)⸨X⸩) 0 = 0 := by
          apply PowerSeries.ext
          intro n
          simp [laurentPowerTail]
        rw [hTail, powerSeriesRadius_zero]
      have hZero : b i = 0 := by
        funext q
        simp [b, hRad, fourierOrdinaryRadiusDefect, cappedFourierOrdinaryRadius]
      refine ⟨fun v => by rw [hRad]; exact ENNReal.zero_lt_top, fun _ => ⟨0, fun q => ?_⟩, ?_⟩
      · rw [hZero, Pi.zero_apply]
      · rw [hZero]
        exact Asymptotics.isLittleO_zero _ _
  have hAll := fourierOrdinaryRadiusDefectBudget_of_finite_min
    (finitePlacesUpTo (numberFieldPrimeFiber F)) (Finset.univ : Finset I)
    (fun v => padicFactorialRadius (finitePlaceRationalPrime v)) R (fun i _ => (hEach i).1)
  refine ⟨F, inferInstance, le_sup_left, Y, hTaylor, fun i => (hEach i).1, fun hs => ?_, ?_⟩
  · exact hAll.1 fun i _ => (hEach i).2.1 hs
  · exact hAll.2 fun i _ => (hEach i).2.2

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The reverse radius bounds apply to the given formal family after a common
number-field extension of its coefficient embedding. -/
theorem exists_radiusBudget_of_realizedLaurentFamily {I K : Type*} [Fintype I] [Field K] [NumberField K]
    (e : K →ₐ[ℚ] κ) (y : I → LaurentSeries K) (u : I → WidePunctured)
    (hTaylor : ∀ i, wideLaurentTaylor (u i) = laurentSeriesMap e.toRingHom (y i))
    (strict : Prop) (hStrict : strict → ∀ i, HasStrictNumerator (u i).val) :
    ∃ (F : IntermediateField ℚ κ) (hNF : NumberField F) (eF : K →ₐ[ℚ] F),
      letI : NumberField F := hNF
      F.val.comp eF = e ∧
      let R (i : I) (v : FinitePlace F) := powerSeriesRadius (laurentPowerTail
        (laurentSeriesMap (finitePlacePadicEmbedding v) (laurentSeriesMap eF.toRingHom (y i))) 0)
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
          ((Finset.univ : Finset I).inf fun i => R i v)
      (∀ i v, 0 < R i v) ∧ (strict → ∃ B, ∀ q, budget q ≤ B) ∧
        budget =o[atTop] fun n => Real.log (n : ℝ) := by
  let e₀ : K →ₐ[ℚ] e.fieldRange :=
    e.codRestrict e.fieldRange.toSubalgebra (fun x => ⟨x, rfl⟩)
  have hSurj : Function.Surjective e₀ := fun x => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp x.property
    exact ⟨a, Subtype.ext ha⟩
  letI : Module.Finite ℚ e.fieldRange := Module.Finite.of_surjective e₀.toLinearMap hSurj
  letI : NumberField e.fieldRange := NumberField.of_module_finite ℚ e.fieldRange
  obtain ⟨F, hNF, hF, Y, hY, hBounds⟩ :=
    exists_radiusBudget_of_finiteLaurentFamily u strict hStrict e.fieldRange
  letI : NumberField F := hNF
  let eF := (IntermediateField.inclusion hF).comp e₀
  have hEF : F.val.comp eF = e := by
    ext x
    rfl
  have hCoeff (i : I) : Y i = laurentSeriesMap eF.toRingHom (y i) := by
    apply laurentSeriesMap_injective F.val.toRingHom
    rw [← hY i, hTaylor i]
    apply HahnSeries.ext
    funext n
    simp only [laurentSeriesMap_coeff]
    exact (DFunLike.congr_fun hEF ((y i).coeff n)).symm
  exact ⟨F, hNF, eF, hEF, by simpa only [hCoeff] using hBounds⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The strict and broad reverse bounds for the common ordinary radius of
an actual Laurent prefactor and its inverse. -/
theorem exists_radiusBudget_of_realizedLaurentUnit {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (e : K →ₐ[ℚ] κ) (Y : (Matrix (Fin d) (Fin d) (LaurentSeries K))ˣ)
    (u w : Matrix (Fin d) (Fin d) WidePunctured)
    (hu : ∀ i j, wideLaurentTaylor (u i j) = laurentSeriesMap e.toRingHom (Y.val i j))
    (hw : ∀ i j, wideLaurentTaylor (w i j) = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j))
    (strict : Prop) (hStrict : strict → ∀ i j, HasStrictNumerator (u i j).val ∧ HasStrictNumerator (w i j).val) :
    ∃ (F : IntermediateField ℚ κ) (hNF : NumberField F) (eF : K →ₐ[ℚ] F),
      letI : NumberField F := hNF
      F.val.comp eF = e ∧
      let V := Units.map (laurentSeriesMap eF.toRingHom).mapMatrix.toMonoidHom Y
      let R (v : FinitePlace F) := min (matrixLaurentRadius (finitePlaceLaurentUnit v V).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v V)⁻¹).val)
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
      (∀ v, 0 < R v) ∧ (strict → ∃ B, ∀ q, budget q ≤ B) ∧
        budget =o[atTop] fun n => Real.log (n : ℝ) := by
  let I := (Fin d × Fin d) ⊕ (Fin d × Fin d)
  let y : I → LaurentSeries K := Sum.elim (fun ij => Y.val ij.1 ij.2) (fun ij => (Y⁻¹).val ij.1 ij.2)
  let r : I → WidePunctured := Sum.elim (fun ij => u ij.1 ij.2) (fun ij => w ij.1 ij.2)
  have hTaylor (i : I) : wideLaurentTaylor (r i) = laurentSeriesMap e.toRingHom (y i) := by
    rcases i with ij | ij
    · exact hu ij.1 ij.2
    · exact hw ij.1 ij.2
  have hAr (hs : strict) (i : I) : HasStrictNumerator (r i).val := by
    rcases i with ij | ij
    · exact (hStrict hs ij.1 ij.2).1
    · exact (hStrict hs ij.1 ij.2).2
  obtain ⟨F, hNF, eF, hE, hPos, hStrictB, hWideB⟩ :=
    exists_radiusBudget_of_realizedLaurentFamily e y r hTaylor strict hAr
  letI : NumberField F := hNF
  let V := Units.map (laurentSeriesMap eF.toRingHom).mapMatrix.toMonoidHom Y
  let s (v : FinitePlace F) (i : I) := powerSeriesRadius (laurentPowerTail
    (laurentSeriesMap (finitePlacePadicEmbedding v) (laurentSeriesMap eF.toRingHom (y i))) 0)
  let R (v : FinitePlace F) := min (matrixLaurentRadius (finitePlaceLaurentUnit v V).val)
    (matrixLaurentRadius ((finitePlaceLaurentUnit v V)⁻¹).val)
  let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
    fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
  have hInf (v : FinitePlace F) : (Finset.univ : Finset I).inf (s v) = R v := by
    rw [Finset.inf_univ_eq_iInf, iInf_sum, iInf_prod, iInf_prod]
    rfl
  have hBudget : (fun q => ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
        ((Finset.univ : Finset I).inf (s v))) = budget :=
    funext fun _ => Finset.sum_congr rfl fun v _ => congrArg _ (hInf v)
  refine ⟨F, hNF, eF, hE, fun v => ?_, ?_, ?_⟩
  · change 0 < R v
    rw [← hInf]
    exact (Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun i _ => hPos i v
  · change strict → ∃ B, ∀ q, budget q ≤ B
    rw [← hBudget]
    exact hStrictB
  · change budget =o[atTop] fun n => Real.log (n : ℝ)
    rw [← hBudget]
    exact hWideB

end EValuesFactorization
