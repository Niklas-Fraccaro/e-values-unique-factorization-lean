import Stage14LaurentPolynomialODEClosure

/-! The first-order Laurent obstruction used in Lemma 16. -/

namespace EValuesFactorization

open StrictEUnit

variable {k : Type*} [Field k] [CharZero k]

/-- The equation `a' + a = 1/z` has no formal Laurent-series solution. -/
theorem laurentDerivative_add_ne_inv_coordinate (a : LaurentSeries k) :
    laurentOrdinaryDerivation a + a ≠ HahnSeries.single (-1 : ℤ) (1 : k) := by
  intro h
  have hres : a.coeff (-1) = 1 := by
    have hr := congrArg (fun f : LaurentSeries k => f.coeff (-1)) h
    change (laurentOrdinaryDerivation a + a).coeff (-1) =
      (HahnSeries.single (-1 : ℤ) (1 : k)).coeff (-1) at hr
    simpa only [HahnSeries.coeff_add, laurentOrdinaryDerivation_coeff, neg_add_cancel,
      Int.cast_zero, zero_mul, zero_add, HahnSeries.coeff_single_same] using hr
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at hres
  have hm : a.order ≤ (-1 : ℤ) := by
    by_contra! hn
    exact one_ne_zero (hres.symm.trans (HahnSeries.coeff_eq_zero_of_lt_order hn))
  have hlower : a.order - 1 < a.order := sub_lt_self _ zero_lt_one
  have hindex : a.order - 1 ≠ (-1 : ℤ) := by omega
  have hmin := congrArg (fun f : LaurentSeries k => f.coeff (a.order - 1)) h
  change (laurentOrdinaryDerivation a + a).coeff (a.order - 1) =
    (HahnSeries.single (-1 : ℤ) (1 : k)).coeff (a.order - 1) at hmin
  rw [HahnSeries.coeff_add, laurentOrdinaryDerivation_coeff, sub_add_cancel,
    HahnSeries.coeff_eq_zero_of_lt_order hlower, add_zero,
    HahnSeries.coeff_single_of_ne hindex] at hmin
  exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega))
    (HahnSeries.coeff_order_ne_zero ha) hmin

/-- In particular the equation has no rational-function solution. -/
theorem rationalDerivative_add_ne_inv_coordinate (a : RatFunc k) :
    stage14_rationalOrdinaryDerivation a + a ≠ (RatFunc.X : RatFunc k)⁻¹ := by
  intro h
  let e := algebraMap (RatFunc k) (LaurentSeries k)
  apply laurentDerivative_add_ne_inv_coordinate (e a)
  change laurentOrdinaryDerivation (algebraMap (RatFunc k) (LaurentSeries k) a) +
      algebraMap (RatFunc k) (LaurentSeries k) a = _
  rw [stage14_rationalLaurent_differential, ← map_add, h, map_inv₀]
  change ((↑(RatFunc.X : RatFunc k) : LaurentSeries k))⁻¹ = _
  rw [RatFunc.coe_X, ← RatFunc.single_inv 1 (one_ne_zero : (1 : k) ≠ 0), inv_one]

end EValuesFactorization
