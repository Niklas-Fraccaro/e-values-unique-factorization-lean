import EValuesFactorization.FormalPhaseDifferential
import LaurentLogOperatorBridge

/-! The formal exponential Laurent–log phase algebra has exact constants. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial

variable {k α : Type*} [Field k] [CharZero k]

local notation "B" => (LaurentSeries k)[X]
local notation "P" => LaurentLattice α B

set_option synthInstance.maxHeartbeats 85000

private theorem infinityDerivative_double_coeff_zero {q : ℕ} (f : B) (n : ℤ)
    (hLow : ∀ j : ℕ, (f.coeff j).coeff (n - (q : ℤ)) = 0) (j : ℕ) :
    ((formalInfinityLaurentLogDerivation q f).coeff j).coeff n = 0 := by
  let x : LaurentSeries k := single (q : ℤ) 1
  let c : LaurentSeries k := single (0 : ℤ) ((q : k)⁻¹)
  let g := logPolynomialEuler (q : k) f
  change (((-Polynomial.C x) * ((algebraMap k B ((q : k)⁻¹)) * g)).coeff j).coeff n = 0
  rw [← map_neg Polynomial.C, Polynomial.coeff_C_mul, formalLaurentLog_algebraMap,
    Polynomial.coeff_C_mul, neg_mul, coeff_neg]
  change -((single (q : ℤ) (1 : k) * (c * g.coeff j)).coeff n) = 0
  have hShift : (single (q : ℤ) (1 : k) * (c * g.coeff j)).coeff n =
      (c * g.coeff j).coeff (n - (q : ℤ)) := by
    rw [← one_mul ((c * g.coeff j).coeff (n - (q : ℤ)))]
    exact (congrArg (fun t : ℤ => (single (q : ℤ) (1 : k) * (c * g.coeff j)).coeff t)
      (by omega : n = (n - (q : ℤ)) + (q : ℤ))).trans coeff_single_mul_add
  rw [hShift]
  have hc : (c * g.coeff j).coeff (n - (q : ℤ)) = ((q : k)⁻¹) * (g.coeff j).coeff (n - (q : ℤ)) := by
    simpa only [add_zero] using
      (coeff_single_mul_add (r := (q : k)⁻¹) (x := g.coeff j) (a := n - (q : ℤ)) (b := (0 : ℤ)))
  rw [hc]
  change -((q : k)⁻¹ * ((logPolynomialEuler (q : k) f).coeff j).coeff (n - (q : ℤ))) = 0
  rw [logPolynomialEuler_double_coeff, hLow j, hLow (j + 1), mul_zero, zero_mul,
    mul_zero, add_zero, mul_zero, neg_zero]

set_option maxHeartbeats 850000 in
/-- A nonzero exponential weight cannot be canceled by the reciprocal
Laurent–log derivative, which strictly raises the lowest Laurent degree. -/
theorem eq_zero_of_formalInfinityLaurentLogDerivation_add_weight
    {q : ℕ} (hq : 0 < q) {c : k} (hc : c ≠ 0) (f : B)
    (h : formalInfinityLaurentLogDerivation q f + c • f = 0) : f = 0 := by
  let e := logPolynomialToCoefficientSeries (K := k)
  let s := e f
  by_contra hf
  have hs : s ≠ 0 := by
    intro he
    exact hf (logPolynomialToCoefficientSeries_injective (he.trans (map_zero e).symm))
  have ht := ne_zero_iff_orderTop.mp hs
  let n := s.orderTop.untop ht
  have hn : s.orderTop = (n : WithTop ℤ) := (WithTop.coe_untop _ ht).symm
  have hLow : s.coeff (n - (q : ℤ)) = 0 := by
    apply coeff_eq_zero_of_lt_orderTop
    rw [hn, WithTop.coe_lt_coe]
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    omega
  have hLow' (j : ℕ) : (f.coeff j).coeff (n - (q : ℤ)) = 0 := by
    rw [← logPolynomialToCoefficientSeries_double_coeff]
    change (s.coeff (n - (q : ℤ))).coeff j = 0
    rw [hLow, Polynomial.coeff_zero]
  apply coeff_orderTop_ne hn
  apply Polynomial.ext
  intro j
  change ((e f).coeff n).coeff j = (0 : k[X]).coeff j
  rw [logPolynomialToCoefficientSeries_double_coeff, Polynomial.coeff_zero]
  have he := congrArg (fun p : B => (p.coeff j).coeff n) h
  change ((formalInfinityLaurentLogDerivation q f + c • f).coeff j).coeff n =
    (0 : LaurentSeries k).coeff n at he
  rw [Polynomial.coeff_add, HahnSeries.coeff_add, Algebra.smul_def, formalLaurentLog_algebraMap,
    Polynomial.coeff_C_mul, infinityDerivative_double_coeff_zero f n hLow' j, zero_add, coeff_zero] at he
  have hConst : (single (0 : ℤ) c * f.coeff j).coeff n = c * (f.coeff j).coeff n := by
    simpa only [add_zero] using (coeff_single_mul_add (r := c) (x := f.coeff j) (a := n) (b := (0 : ℤ)))
  rw [hConst] at he
  exact (mul_eq_zero.mp he).resolve_left hc

/-- There are no additional constants in the reciprocal Laurent–log differential ring. -/
theorem exists_scalar_of_formalInfinityLaurentLogDerivation_eq_zero
    {q : ℕ} (hq : 0 < q) (f : B) (hf : formalInfinityLaurentLogDerivation q f = 0) :
    ∃ c : k, f = algebraMap k B c := by
  change (-Polynomial.C (single (q : ℤ) (1 : k))) *
    (algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) f) = 0 at hf
  have hqk : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hMonomial : (single (q : ℤ) (1 : k) : LaurentSeries k) ≠ 0 :=
    ne_zero_of_coeff_ne_zero (by rw [coeff_single_same]; exact one_ne_zero)
  have h := (mul_eq_zero.mp hf).resolve_left
    (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hMonomial))
  have hs : logPolynomialEuler (q : k) f = 0 :=
    (mul_eq_zero.mp h).resolve_left ((map_ne_zero (algebraMap k B)).mpr (inv_ne_zero hqk))
  obtain ⟨c, hc⟩ := (logPolynomialEuler_eq_zero_iff_exists_scalar (q : k) hqk f).mp hs
  exact ⟨c, hc.trans (formalLaurentLog_algebraMap c).symm⟩

/-- Every horizontal element is a ground scalar when the phase lattice
has distinct exponential weights. -/
theorem exists_scalar_of_phaseInfinityDerivation_eq_zero
    {q : ℕ} (hq : 0 < q) (w : (α →₀ ℤ) →+ k) (hw : Function.Injective w)
    (f : P) (hf : phaseDerivation (formalInfinityLaurentLogDerivation q) w f = 0) :
    ∃ c : k, f = algebraMap k P c := by
  have hAt (a : α →₀ ℤ) : formalInfinityLaurentLogDerivation q (f a) + w a • f a = 0 := by
    have he := congrArg (fun p : P => p a) hf
    change (phaseDerivation (formalInfinityLaurentLogDerivation q) w f) a = (0 : P) a at he
    rwa [phaseDerivation_apply, Finsupp.zero_apply] at he
  have h0 := hAt 0
  rw [Algebra.smul_def, w.map_zero, map_zero (algebraMap k B), zero_mul, add_zero] at h0
  obtain ⟨c, hc⟩ := exists_scalar_of_formalInfinityLaurentLogDerivation_eq_zero hq (f 0) h0
  refine ⟨c, Finsupp.ext fun a => ?_⟩
  change f a = (AddMonoidAlgebra.single (0 : α →₀ ℤ) (algebraMap k B c)) a
  by_cases ha : a = 0
  · subst a
    change f 0 = Finsupp.single (0 : α →₀ ℤ) (algebraMap k B c) 0
    rw [Finsupp.single_eq_same, hc]
  · change f a = Finsupp.single (0 : α →₀ ℤ) (algebraMap k B c) a
    rw [Finsupp.single_eq_of_ne (Ne.symm ha)]
    exact eq_zero_of_formalInfinityLaurentLogDerivation_add_weight hq
      (fun he => ha (hw (he.trans (map_zero w).symm))) _ (hAt a)

end EValuesFactorization
