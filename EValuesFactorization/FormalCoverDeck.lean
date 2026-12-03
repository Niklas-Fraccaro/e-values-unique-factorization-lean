import EValuesFactorization.FormalPowerDownsampling
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The deck action on the formal Laurent coordinate and descent of its fixed series. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {k : Type*} [Field k]

/-- Rescale the Laurent coordinate by a nonzero constant. -/
def formalLaurentRescale (ζ : kˣ) : k⸨X⸩ →+* k⸨X⸩ :=
  IsLocalization.Away.lift (PowerSeries.X : k⟦X⟧)
    (g := (ofPowerSeries ℤ k).comp (PowerSeries.rescale (ζ : k))) (by
      rw [RingHom.comp_apply, PowerSeries.rescale_X, map_mul, ofPowerSeries_C, C_apply, ofPowerSeries_X,
        single_mul_single, mul_one, zero_add, isUnit_iff_ne_zero]
      exact single_ne_zero ζ.ne_zero)

@[simp] theorem formalLaurentRescale_ofPowerSeries (ζ : kˣ) (a : k⟦X⟧) :
    formalLaurentRescale ζ (ofPowerSeries ℤ k a) = ofPowerSeries ℤ k (PowerSeries.rescale (ζ : k) a) :=
  IsLocalization.Away.lift_eq _ _ a

private theorem formalLaurentRescale_single_one (ζ : kˣ) :
    formalLaurentRescale ζ (single 1 1) = single 1 (ζ : k) := by
  rw [← ofPowerSeries_X, formalLaurentRescale_ofPowerSeries, PowerSeries.rescale_X,
    map_mul, ofPowerSeries_C, C_apply, ofPowerSeries_X, single_mul_single, zero_add, mul_one]

theorem formalLaurentRescale_single (ζ : kˣ) (n : ℤ) :
    formalLaurentRescale ζ (single n 1) = single n ((ζ : k) ^ n) := by
  rw [RatFunc.single_zpow, map_zpow₀, formalLaurentRescale_single_one]
  have h : (single 1 (ζ : k) : k⸨X⸩) = C (ζ : k) * single 1 1 := by
    rw [C_apply, single_mul_single, zero_add, mul_one]
  rw [h, mul_zpow, ← map_zpow₀, ← RatFunc.single_zpow, C_apply,
    single_mul_single, zero_add, mul_one]

/-- Rescaling multiplies exactly the coefficient of degree `n` by `ζ^n`,
including negative degrees. -/
theorem formalLaurentRescale_coeff (ζ : kˣ) (a : k⸨X⸩) (n : ℤ) :
    (formalLaurentRescale ζ a).coeff n = (ζ : k) ^ n * a.coeff n := by
  let d := a.order
  let f := a.powerSeriesPart
  have hDecomp : (single d 1 : k⸨X⸩) * ofPowerSeries ℤ k f = a :=
    LaurentSeries.single_order_mul_powerSeriesPart a
  have h (u : k⸨X⸩) (c : k) : (single d c * u).coeff n = c * u.coeff (n - d) := by
    have hnd : n - d + d = n := by omega
    exact (congrArg (fun i => (single d c * u).coeff i) hnd.symm).trans coeff_single_mul_add
  rw [← hDecomp, map_mul, formalLaurentRescale_single, formalLaurentRescale_ofPowerSeries, h, h, one_mul]
  by_cases hn : 0 ≤ n - d
  · have hs : ((n - d).toNat : ℤ) = n - d := Int.toNat_of_nonneg hn
    have hCoeff (p : k⟦X⟧) :
        (ofPowerSeries ℤ k p).coeff (n - d) = PowerSeries.coeff k (n - d).toNat p := by
      exact (congrArg (fun i => (ofPowerSeries ℤ k p).coeff i) hs).symm.trans
        (ofPowerSeries_apply_coeff p (n - d).toNat)
    rw [hCoeff, hCoeff, PowerSeries.coeff_rescale,
      ← zpow_natCast, ← mul_assoc, ← zpow_add₀ ζ.ne_zero, hs, add_sub_cancel]
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (lt_of_not_ge hn),
      if_pos (lt_of_not_ge hn), mul_zero, mul_zero]

/-- Repeated rescaling by a root of unity has the corresponding finite
period on the entire formal Laurent field. -/
theorem formalLaurentRescale_iterate_of_pow_eq_one (ζ : kˣ) (q : ℕ)
    (hζ : (ζ : k) ^ q = 1) (a : k⸨X⸩) :
    (formalLaurentRescale ζ)^[q] a = a := by
  have hCoeff (r : ℕ) (n : ℤ) :
      ((formalLaurentRescale ζ)^[r] a).coeff n = ((ζ : k) ^ n) ^ r * a.coeff n := by
    induction r with
    | zero => simp [Function.iterate_zero]
    | succ r hr =>
        rw [Function.iterate_succ_apply', formalLaurentRescale_coeff, hr, ← mul_assoc, pow_succ']
  apply HahnSeries.ext
  funext n
  rw [hCoeff, ← zpow_natCast, ← zpow_mul, mul_comm n (q : ℤ), zpow_mul, zpow_natCast, hζ,
    one_zpow, one_mul]

/-- A Laurent series in one eigenspace of the cyclic deck action is a
monomial times an ordinary Laurent series in the unramified coordinate. -/
theorem exists_formalLaurentExpand_of_rescale_eigen
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (j : ℤ) (a : k⸨X⸩) (hEigen : formalLaurentRescale ζ a = (ζ : k) ^ j • a) :
    ∃ b : k⸨X⸩, a = single j 1 * TateDisk.formalLaurentExpand k q hq b := by
  classical
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have hDegree (n : ℤ) (hn : a.coeff n ≠ 0) : (q : ℤ) ∣ n - j := by
    have h := congrArg (fun f : k⸨X⸩ => f.coeff n) hEigen
    change (formalLaurentRescale ζ a).coeff n = (((ζ : k) ^ j) • a).coeff n at h
    rw [formalLaurentRescale_coeff, coeff_smul, smul_eq_mul] at h
    have hp := mul_right_cancel₀ hn h
    apply (hζ.zpow_eq_one_iff_dvd (n - j)).mp
    rw [zpow_sub₀ ζ.ne_zero, hp, div_self (zpow_ne_zero _ ζ.ne_zero)]
  have hOrder := hDegree a.order (coeff_order_ne_zero ha)
  have hSupport (n : ℕ) (hn : ¬ q ∣ n) : PowerSeries.coeff k n a.powerSeriesPart = 0 := by
    rw [LaurentSeries.powerSeriesPart_coeff]
    by_contra hc
    have hd := Int.dvd_sub (hDegree (a.order + n) hc) hOrder
    apply hn
    apply Int.natCast_dvd_natCast.mp
    convert hd using 1
    omega
  obtain ⟨l, hl⟩ := hOrder
  have hOrder' : j + (q : ℤ) * l = a.order := by omega
  have hMonomial : TateDisk.formalLaurentExpand k q hq (single l 1) = single ((q : ℤ) * l) 1 :=
    HahnSeries.embDomain_single
  let g : k⸨X⸩ := (downsamplePowerSeries q a.powerSeriesPart : k⟦X⟧)
  refine ⟨single l 1 * g, ?_⟩
  rw [map_mul, hMonomial, formalLaurentExpand_downsamplePowerSeries hq _ hSupport,
    ← mul_assoc, single_mul_single, one_mul, hOrder']
  exact (LaurentSeries.single_order_mul_powerSeriesPart a).symm

end EValuesFactorization
