import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Formal roots with prescribed constant coefficient and their Taylor comparison. -/

noncomputable section

open scoped PowerSeries

namespace EValuesFactorization

private theorem powerSeries_smodEq_iff {K : Type*} [CommRing K]
    {f g : K⟦X⟧} {n : ℕ} :
    f ≡ g [SMOD ((Ideal.span ({PowerSeries.X} : Set K⟦X⟧)) ^ n • ⊤ :
      Submodule K⟦X⟧ K⟦X⟧)] ↔
      ∀ i < n, PowerSeries.coeff K i f = PowerSeries.coeff K i g := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- Formal power series are complete for the powers of the variable ideal. -/
theorem powerSeries_isAdicComplete_span_X (K : Type*) [CommRing K] :
    IsAdicComplete (Ideal.span ({PowerSeries.X} : Set K⟦X⟧)) K⟦X⟧ where
  haus' f hf := PowerSeries.ext fun i => powerSeries_smodEq_iff.mp (hf (i + 1)) i (Nat.lt_succ_self i)
  prec' f hf := by
    refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff K i (f (i + 1))), fun n => ?_⟩
    apply powerSeries_smodEq_iff.mpr
    intro i hi
    rw [PowerSeries.coeff_mk]
    exact (powerSeries_smodEq_iff.mp (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm

section Field

variable {K : Type*} [Field K] {m : ℕ} {c : K}

/-- A tame root with a prescribed nonzero constant coefficient is unique. -/
theorem formalPowerSeriesRoot_unique (hm : (m : K) ≠ 0) (hc : c ≠ 0)
    {a b : K⟦X⟧} (hpow : a ^ m = b ^ m)
    (ha : PowerSeries.constantCoeff K a = c) (hb : PowerSeries.constantCoeff K b = c) : a = b := by
  let d := ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)
  have hd : PowerSeries.constantCoeff K d = (m : K) * c ^ (m - 1) := by
    simp only [d, map_sum, map_mul, map_pow, ha, hb]
    exact geom_sum₂_self c m
  have hne : d ≠ 0 := by
    intro h
    exact mul_ne_zero hm (pow_ne_zero _ hc) (by simpa only [h, map_zero] using hd.symm)
  have hmul : d * (a - b) = 0 := by
    change (∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) * (a - b) = 0
    rw [geom_sum₂_mul, hpow, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Hensel lifting selects a unique tame root with the prescribed nonzero
constant coefficient. -/
theorem existsUnique_formalPowerSeriesRoot (f : K⟦X⟧)
    (hm : (m : K) ≠ 0) (hc : c ≠ 0) (hf : PowerSeries.constantCoeff K f = c ^ m) :
    ∃! a : K⟦X⟧, a ^ m = f ∧ PowerSeries.constantCoeff K a = c := by
  let I := Ideal.span ({PowerSeries.X} : Set K⟦X⟧)
  letI : IsAdicComplete I K⟦X⟧ := powerSeries_isAdicComplete_span_X K
  let P := (Polynomial.X : Polynomial K⟦X⟧) ^ m - Polynomial.C f
  have hm0 : m ≠ 0 := fun h => hm (by simp [h])
  have hMon : P.Monic := Polynomial.monic_X_pow_sub_C f hm0
  have hMem {p : K⟦X⟧} : p ∈ I ↔ PowerSeries.constantCoeff K p = 0 := by
    change p ∈ Ideal.span ({PowerSeries.X} : Set K⟦X⟧) ↔ _
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hEval : P.eval (PowerSeries.C K c) ∈ I := hMem.mpr (by simp [P, hf])
  have hDer : IsUnit (P.derivative.eval (PowerSeries.C K c)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    simpa [P, Polynomial.derivative_X_pow] using mul_ne_zero hm (pow_ne_zero (m - 1) hc)
  obtain ⟨a, ha, haC⟩ := HenselianRing.is_henselian P hMon (PowerSeries.C K c)
    hEval (hDer.map (Ideal.Quotient.mk I))
  have haPow : a ^ m = f := by simpa [P, Polynomial.IsRoot, sub_eq_zero] using ha
  have haConst : PowerSeries.constantCoeff K a = c := by
    simpa [sub_eq_zero] using hMem.mp haC
  exact ⟨a, ⟨haPow, haConst⟩, fun b hb =>
    formalPowerSeriesRoot_unique hm hc (hb.1.trans haPow.symm) hb.2 haConst⟩

/-- The formal tame root with the specified constant coefficient. -/
def formalPowerSeriesRoot (f : K⟦X⟧)
    (hm : (m : K) ≠ 0) (hc : c ≠ 0) (hf : PowerSeries.constantCoeff K f = c ^ m) : K⟦X⟧ :=
  (existsUnique_formalPowerSeriesRoot f hm hc hf).exists.choose

theorem formalPowerSeriesRoot_spec (f : K⟦X⟧)
    (hm : (m : K) ≠ 0) (hc : c ≠ 0) (hf : PowerSeries.constantCoeff K f = c ^ m) :
    (formalPowerSeriesRoot f hm hc hf) ^ m = f ∧
      PowerSeries.constantCoeff K (formalPowerSeriesRoot f hm hc hf) = c :=
  (existsUnique_formalPowerSeriesRoot f hm hc hf).exists.choose_spec

/-- After coefficient extension, every root with the matching constant is the
coefficient extension of the chosen formal root. -/
theorem eq_map_formalPowerSeriesRoot {L : Type*} [Field L] (ι : K →+* L)
    (f : K⟦X⟧) (hm : (m : K) ≠ 0) (hc : c ≠ 0) (hf : PowerSeries.constantCoeff K f = c ^ m)
    (a : L⟦X⟧) (ha : a ^ m = PowerSeries.map ι f)
    (haConst : PowerSeries.constantCoeff L a = ι c) :
    a = PowerSeries.map ι (formalPowerSeriesRoot f hm hc hf) := by
  have hmL : (m : L) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero ι).mpr hm
  have hcL : ι c ≠ 0 := (map_ne_zero ι).mpr hc
  obtain ⟨hPow, hConst⟩ := formalPowerSeriesRoot_spec f hm hc hf
  refine formalPowerSeriesRoot_unique hmL hcL ?_ haConst ?_
  · rw [ha, ← map_pow, hPow]
  · change ι (PowerSeries.constantCoeff K (formalPowerSeriesRoot f hm hc hf)) = ι c
    rw [hConst]

/-- Over any coefficient field extension, an arbitrary root differs from the
chosen formal root by a constant root of unity. -/
theorem exists_rootOfUnity_mul_map_formalPowerSeriesRoot {L : Type*} [Field L] (ι : K →+* L)
    (f : K⟦X⟧) (hm : (m : K) ≠ 0) (hc : c ≠ 0) (hf : PowerSeries.constantCoeff K f = c ^ m)
    (a : L⟦X⟧) (ha : a ^ m = PowerSeries.map ι f) :
    ∃ z : L, z ^ m = 1 ∧
      a = PowerSeries.C L z * PowerSeries.map ι (formalPowerSeriesRoot f hm hc hf) := by
  have hm0 : m ≠ 0 := fun h => hm (by simp [h])
  have hmL : (m : L) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero ι).mpr hm
  have hcL : ι c ≠ 0 := (map_ne_zero ι).mpr hc
  let b := PowerSeries.constantCoeff L a
  have hb : b ^ m = (ι c) ^ m := calc
    b ^ m = PowerSeries.constantCoeff L (a ^ m) := (map_pow _ _ _).symm
    _ = ι (PowerSeries.constantCoeff K f) := by rw [ha]; rfl
    _ = (ι c) ^ m := by rw [hf, map_pow]
  have hbNe : b ≠ 0 := by
    intro h
    rw [h, zero_pow hm0] at hb
    exact pow_ne_zero m hcL hb.symm
  let z := b / ι c
  have hz : z ^ m = 1 := by rw [show z = b / ι c from rfl, div_pow, hb, div_self (pow_ne_zero m hcL)]
  obtain ⟨hPow, hConst⟩ := formalPowerSeriesRoot_spec f hm hc hf
  refine ⟨z, hz, formalPowerSeriesRoot_unique hmL hbNe ?_ rfl ?_⟩
  · simp only [mul_pow, ← map_pow, hz, map_one, one_mul, hPow, ha]
  · rw [map_mul, PowerSeries.constantCoeff_C]
    change z * ι (PowerSeries.constantCoeff K (formalPowerSeriesRoot f hm hc hf)) = b
    rw [hConst]
    exact div_mul_cancel₀ b hcL

/-- The Taylor series of a normalized analytic root agrees with the matching
formal branch under the coefficient embedding. -/
theorem taylor_eq_map_formalPowerSeriesRoot {L A : Type*} [Field L] [CommRing A]
    (ι : K →+* L) (taylor : A →+* L⟦X⟧) (f : K⟦X⟧)
    (hm : (m : K) ≠ 0) (hc : c ≠ 0) (hf : PowerSeries.constantCoeff K f = c ^ m)
    {u v : A} (hv : v ^ m = u) (hu : taylor u = PowerSeries.map ι f)
    (hvConst : PowerSeries.constantCoeff L (taylor v) = ι c) :
    taylor v = PowerSeries.map ι (formalPowerSeriesRoot f hm hc hf) :=
  eq_map_formalPowerSeriesRoot ι f hm hc hf (taylor v) (by rw [← map_pow, hv, hu]) hvConst

end Field

end EValuesFactorization
