import WideEIntegralClosed.BroadBorelSelection
import EValuesFactorization.LaurentCoefficientMap

/-! Existence of Borel companions over larger coefficient fields. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries BigOperators Classical

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- A Borel series selected over one coefficient field has literal minimal
cyclic data over any number field containing the selected field. -/
theorem BroadBorelCompanion.exists_minimalCyclic_of_le {a : ℕ → κ}
    (C : BroadBorelCompanion a) (F : IntermediateField ℚ κ) [NumberField F]
    (hF : C.coefficientField ≤ F) :
    let hm (k : ℕ) := hF (C.coefficients_mem k)
    let G := PowerSeries.mk (ordinaryBorelFieldCoefficient F a hm)
    ∃ (n : ℕ) (c : Fin (n + 1) → RatFunc F),
      OrdinaryBorelMinimalCyclicData (ofPowerSeries ℤ F G) (n + 1) c := by
  intro hm G
  let E := C.coefficientField
  letI : NumberField E := C.numberField
  let ψ := (IntermediateField.inclusion hF).toRingHom
  let G₀ := PowerSeries.mk (ordinaryBorelFieldCoefficient E a C.coefficients_mem)
  have hG : PowerSeries.map ψ G₀ = G := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map]
    change ψ (PowerSeries.coeff E k (PowerSeries.mk _)) = PowerSeries.coeff F k (PowerSeries.mk _)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rfl
  let r := C.rankMinusOne + 1
  let T := C.clearingPolynomial
  let U := C.clearingMatrix
  have hT : T ≠ 0 := C.denominator_ne_zero
  obtain ⟨_, hEq⟩ := minimal_companion_powerSeries_clearing G₀ r C.companionCoefficients C.minimal
    T U C.clears_companion
  let q : Fin (r + 1) → E[X] := Fin.lastCases T (fun j => -U (Fin.last C.rankMinusOne) j)
  let Δ := PowerSeries.derivative E
  have hLast := hEq (Fin.last C.rankMinusOne)
  change (T : E⟦X⟧) * Δ (Δ^[C.rankMinusOne] G₀) = ∑ j : Fin r, (U (Fin.last C.rankMinusOne) j : E⟦X⟧) * Δ^[j.val] G₀ at hLast
  rw [← Function.iterate_succ_apply' (⇑Δ) C.rankMinusOne G₀] at hLast
  have hAnn : (∑ i : Fin (r + 1), (q i : E⟦X⟧) * Δ^[i.val] G₀) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, Polynomial.coe_neg,
      Fin.coe_castSucc, neg_mul, Finset.sum_neg_distrib, Fin.val_last]
    rw [hLast, neg_add_cancel]
  let q₁ := fun i => (q i).map ψ
  have hq₁ : ∃ i, q₁ i ≠ 0 := ⟨Fin.last r, by
    change (q (Fin.last r)).map ψ ≠ 0
    rw [show q (Fin.last r) = T from Fin.lastCases_last]
    exact (Polynomial.map_ne_zero_iff ψ.injective).mpr hT⟩
  let Δ₁ := PowerSeries.derivative F
  have hAnn₁ : (∑ i, (q₁ i : F⟦X⟧) * Δ₁^[i.val] G) = 0 := by
    have h := congrArg (PowerSeries.map ψ) hAnn
    rw [map_sum, map_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul, ordinaryBorel_map_iterate_derivative, hG]
    congr 1
    ext k
    simp [q₁]
  have hRel := ordinaryBorel_laurent_scalar_relation G r q₁ hq₁ hAnn₁
  have hg₀ : ofPowerSeries ℤ E G₀ ≠ 0 := by
    have h := C.minimal.1.ne_zero (0 : Fin r)
    simpa only [Fin.val_zero, Function.iterate_zero_apply] using h
  have hg : ofPowerSeries ℤ F G ≠ 0 := by
    rw [← hG, ← laurentSeriesMap_ofPowerSeries]
    exact (map_ne_zero_iff _ (laurentSeriesMap_injective ψ)).mpr hg₀
  obtain ⟨r', hr', c', hCyc⟩ := ordinaryBorel_exists_minimal_cyclic _ hg hRel
  cases r' with
  | zero => omega
  | succ n => exact ⟨n, c', hCyc⟩

end EValuesFactorization
