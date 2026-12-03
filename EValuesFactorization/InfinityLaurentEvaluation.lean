import EValuesFactorization.InfinityPhaseScalarAction
import EValuesFactorization.LaurentGaugeFiltration

/-! Literal Laurent-to-series evaluation at the inverse ramified coordinate. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

/-- Evaluate a finite Laurent polynomial at the reciprocal ramified coordinate. -/
def infinityLaurentEvaluation (q : ℕ) (hq : 0 < q) : LaurentPolynomial K →+* LaurentSeries K :=
  (TateDisk.formalLaurentExpand K q hq).comp (laurentPolynomialToSeriesAtInfinity (K := K)).toRingHom

@[simp] theorem infinityLaurentEvaluation_T (q : ℕ) (hq : 0 < q) (i : ℤ) :
    infinityLaurentEvaluation q hq (LaurentPolynomial.T i : LaurentPolynomial K) =
      single (-(q : ℤ) * i) (1 : K) := by
  have h : laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.T i : LaurentPolynomial K) =
      single (-i) (1 : K) := by
    change laurentPolynomialToSeries (LaurentPolynomial.invert (LaurentPolynomial.T i : LaurentPolynomial K)) = _
    rw [LaurentPolynomial.invert_T]
    exact laurentPolynomialToSeries_single (-i) 1
  change TateDisk.formalLaurentExpand K q hq (laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.T i)) = _
  rw [h, neg_mul, ← mul_neg]
  rw [TateDisk.formalLaurentExpand]
  exact embDomain_single

@[simp] theorem infinityLaurentEvaluation_C (q : ℕ) (hq : 0 < q) (c : K) :
    infinityLaurentEvaluation q hq (LaurentPolynomial.C c) = algebraMap K (LaurentSeries K) c := by
  have h : laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.C c) = single (0 : ℤ) c := by
    change laurentPolynomialToSeries (LaurentPolynomial.invert (LaurentPolynomial.C c)) = _
    rw [LaurentPolynomial.invert_C]
    exact laurentPolynomialToSeries_single 0 c
  change TateDisk.formalLaurentExpand K q hq (laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.C c)) = _
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  have h' : TateDisk.formalLaurentExpand K q hq (single (0 : ℤ) c) = single ((q : ℤ) * 0) c := by
    rw [TateDisk.formalLaurentExpand]
    exact embDomain_single
  simpa only [mul_zero] using h'

@[simp] theorem infinityLaurentEvaluation_toLaurent (q : ℕ) (hq : 0 < q) (p : K[X]) :
    infinityLaurentEvaluation q hq (Polynomial.toLaurent p) =
      Polynomial.aeval (single (-(q : ℤ)) (1 : K) : LaurentSeries K) p := by
  let e := infinityLaurentEvaluation (K := K) q hq
  have h : e.comp Polynomial.toLaurent =
      (Polynomial.aeval (single (-(q : ℤ)) (1 : K) : LaurentSeries K)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change e (Polynomial.toLaurent (Polynomial.C c)) = Polynomial.aeval (single (-(q : ℤ)) (1 : K) : LaurentSeries K) (Polynomial.C c)
      rw [Polynomial.toLaurent_C, infinityLaurentEvaluation_C, aeval_C]
    · change e (Polynomial.toLaurent Polynomial.X) = Polynomial.aeval (single (-(q : ℤ)) (1 : K) : LaurentSeries K) Polynomial.X
      rw [Polynomial.toLaurent_X, infinityLaurentEvaluation_T, mul_one, aeval_X]
  exact DFunLike.congr_fun h p

end EValuesFactorization
