import EValuesFactorization.DworkNormReduction
import EValuesFactorization.LogTateGaussNorm
import Mathlib.Algebra.Polynomial.ofFn

/-! Coefficientwise reduction of integral unit-disk functions to residue polynomials. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K k : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] [CommRing k]

local notation "O" => normUnitBall K
local notation "T" => normUnitBall (TateDisk K 1)

/-- Every Taylor coefficient of an integral unit-disk function is integral. -/
def unitDiskIntegralCoeff (f : T) (n : ℕ) : O :=
  ⟨PowerSeries.coeff K n (taylor 1 (f : TateDisk K 1)), by
    have h := weighted_taylor_coeff_le 1 (f : TateDisk K 1) n
    simpa using h.trans f.property⟩

private def integralUnitDiskTaylor : T →+* O⟦X⟧ := by
  let c : T →+* K⟦X⟧ := (taylor 1).comp (T).subtype
  let v : O⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (O).subtype
  let f (g : T) : O⟦X⟧ := PowerSeries.mk (unitDiskIntegralCoeff g)
  have hf (g : T) : v (f g) = c g := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff K n (PowerSeries.map (O).subtype (PowerSeries.mk (unitDiskIntegralCoeff g))) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  have hInj : Function.Injective v := PowerSeries.map_injective (O).subtype Subtype.val_injective
  exact
    { toFun := f
      map_zero' := hInj (by rw [hf, c.map_zero, v.map_zero])
      map_one' := hInj (by rw [hf, c.map_one, v.map_one])
      map_add' := fun a b => hInj (by rw [hf, v.map_add, hf, hf, c.map_add])
      map_mul' := fun a b => hInj (by rw [hf, v.map_mul, hf, hf, c.map_mul]) }

private def unitDiskResidueSeries (red : O →+* k) : T →+* k⟦X⟧ :=
  (PowerSeries.map red).comp integralUnitDiskTaylor

private theorem coeff_unitDiskResidueSeries (red : O →+* k) (f : T) (n : ℕ) :
    PowerSeries.coeff k n (unitDiskResidueSeries red f) = red (unitDiskIntegralCoeff f n) := by
  change PowerSeries.coeff k n (PowerSeries.map red (PowerSeries.mk (unitDiskIntegralCoeff f))) = _
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]

private theorem exists_unitDiskResiduePolynomial (red : O →+* k)
    (hKernel : ∀ a : O, ‖(a : K)‖ < 1 → red a = 0) (f : T) :
    ∃ p : k[X], (p : k⟦X⟧) = unitDiskResidueSeries red f := by
  classical
  obtain ⟨P, hP⟩ := (denseRange_coe : DenseRange (fun p : GaussPolynomial K 1 =>
    (p : TateDisk K 1))).exists_dist_lt (f : TateDisk K 1) (zero_lt_one : (0 : ℝ) < 1)
  rw [dist_eq_norm] at hP
  let N := (P : K[X]).natDegree + 1
  let c := fun n => PowerSeries.coeff k n (unitDiskResidueSeries red f)
  let p := Polynomial.ofFn N (fun i => c i)
  refine ⟨p, PowerSeries.ext fun n => ?_⟩
  rw [Polynomial.coeff_coe]
  by_cases hn : n < N
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hn
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn), coeff_unitDiskResidueSeries]
    symm
    apply hKernel
    have hDiff := weighted_taylor_coeff_le 1 ((f : TateDisk K 1) - (P : TateDisk K 1)) n
    rw [map_sub, map_sub, coeff_taylor_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_succ_le (le_of_not_gt hn)), sub_zero] at hDiff
    have hNorm : ‖PowerSeries.coeff K n (taylor 1 (f : TateDisk K 1))‖ ≤
        ‖(f : TateDisk K 1) - (P : TateDisk K 1)‖ := by simpa using hDiff
    exact hNorm.trans_lt hP

/-- The unit-disk Gauss unit ball reduces coefficientwise to the polynomial
ring of the residue field. The reduced Taylor series has finite support. -/
def unitDiskReduction (red : O →+* k) (hKernel : ∀ a : O, ‖(a : K)‖ < 1 → red a = 0) :
    T →+* k[X] := by
  let f := fun g : T => (exists_unitDiskResiduePolynomial red hKernel g).choose
  let c : k[X] →+* k⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  let R := unitDiskResidueSeries red
  have hf (g : T) : c (f g) = R g := (exists_unitDiskResiduePolynomial red hKernel g).choose_spec
  have hInj : Function.Injective c := Polynomial.coe_injective k
  exact
    { toFun := f
      map_zero' := hInj (by rw [hf, R.map_zero, c.map_zero])
      map_one' := hInj (by rw [hf, R.map_one, c.map_one])
      map_add' := fun a b => hInj (by rw [hf, c.map_add, hf, hf, R.map_add])
      map_mul' := fun a b => hInj (by rw [hf, c.map_mul, hf, hf, R.map_mul]) }

theorem coeff_unitDiskReduction (red : O →+* k) (hKernel : ∀ a : O, ‖(a : K)‖ < 1 → red a = 0)
    (f : T) (n : ℕ) :
    (unitDiskReduction red hKernel f).coeff n = red (unitDiskIntegralCoeff f n) := by
  have h := (exists_unitDiskResiduePolynomial red hKernel f).choose_spec
  change ((unitDiskReduction red hKernel f : k[X]) : k⟦X⟧) = unitDiskResidueSeries red f at h
  rw [← Polynomial.coeff_coe, h, coeff_unitDiskResidueSeries]

omit [CompleteSpace K] in
private theorem norm_integralPolynomial_le_one (p : O[X]) :
    ‖(↑(show GaussPolynomial K 1 from p.map (O).subtype) : TateDisk K 1)‖ ≤ 1 := by
  rw [UniformSpace.Completion.norm_coe]
  change (gaussNNNorm 1 (p.map (O).subtype) : ℝ) ≤ 1
  have h : gaussNNNorm 1 (p.map (O).subtype) ≤ 1 := by
    apply Finset.sup_le
    intro n _
    rw [Polynomial.coeff_map, one_pow, mul_one]
    exact_mod_cast (p.coeff n).property
  exact_mod_cast h

theorem unitDiskReduction_surjective (red : O →+* k) (hKernel : ∀ a : O, ‖(a : K)‖ < 1 → red a = 0)
    (hSurj : Function.Surjective red) : Function.Surjective (unitDiskReduction red hKernel) := by
  intro q
  obtain ⟨p, hp⟩ := Polynomial.map_surjective red hSurj q
  let f : T := ⟨(↑(show GaussPolynomial K 1 from p.map (O).subtype) : TateDisk K 1),
    norm_integralPolynomial_le_one p⟩
  refine ⟨f, ?_⟩
  ext n
  rw [coeff_unitDiskReduction, ← hp, Polynomial.coeff_map]
  apply congrArg red
  apply Subtype.ext
  change PowerSeries.coeff K n (taylor 1 (↑(show GaussPolynomial K 1 from p.map (O).subtype))) =
    (p.coeff n : K)
  rw [coeff_taylor_coe, Polynomial.coeff_map]
  rfl

theorem unitDiskReduction_eq_zero_iff (red : O →+* k)
    (hKernel : ∀ a : O, red a = 0 ↔ ‖(a : K)‖ < 1) (f : T) :
    unitDiskReduction red (fun a => (hKernel a).mpr) f = 0 ↔ ‖(f : TateDisk K 1)‖ < 1 := by
  constructor
  · intro h
    by_cases hZero : (f : TateDisk K 1) = 0
    · rw [hZero, norm_zero]
      exact zero_lt_one
    · obtain ⟨n, hn⟩ := exists_weighted_taylor_coeff_eq_norm (f : TateDisk K 1) hZero
      have hNorm : ‖(unitDiskIntegralCoeff f n : K)‖ = ‖(f : TateDisk K 1)‖ := by
        simpa [unitDiskIntegralCoeff] using hn
      rw [← hNorm, ← hKernel, ← coeff_unitDiskReduction red (fun a => (hKernel a).mpr), h]
      exact Polynomial.coeff_zero _
  · intro h
    ext n
    rw [coeff_unitDiskReduction, Polynomial.coeff_zero, hKernel]
    have hCoeff := weighted_taylor_coeff_le 1 (f : TateDisk K 1) n
    exact (show ‖(unitDiskIntegralCoeff f n : K)‖ ≤ ‖(f : TateDisk K 1)‖ by
      simpa [unitDiskIntegralCoeff] using hCoeff).trans_lt h

/-- At radius one the Gauss norm takes values in the coefficient norm group. -/
theorem exists_norm_eq_coeffField (f : TateDisk K 1) : ∃ c : K, ‖c‖ = ‖f‖ := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  · obtain ⟨n, hn⟩ := exists_weighted_taylor_coeff_eq_norm f hf
    exact ⟨PowerSeries.coeff K n (taylor 1 f), by simpa using hn⟩

end EValuesFactorization.TateDisk
