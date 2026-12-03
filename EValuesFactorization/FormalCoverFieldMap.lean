import EValuesFactorization.FormalPhaseDifferential
import EValuesFactorization.LaurentFourierGauge
import EValuesFactorization.LaurentCoefficientDerivation
import Stage38SourceDifferentialTransport

/-! The two local differential gauges are compatible with extension of constants. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

set_option synthInstance.maxHeartbeats 85000

private theorem formalLaurentLogDerivation_eq_stage38 (q : ℕ) (f : (LaurentSeries K)[X]) :
    formalLaurentLogDerivation q f = stage38_sourceEuler q f := by
  change algebraMap K (LaurentSeries K)[X] ((q : K)⁻¹) * logPolynomialEuler (q : K) f = _
  rw [formalLaurentLog_algebraMap, stage38_sourceEuler_apply]

theorem formalCoverFieldMap_euler (e : K →+* L) (q : ℕ) (f : (LaurentSeries K)[X]) :
    stage38_logMap e (formalLaurentLogDerivation q f) =
      formalLaurentLogDerivation q (stage38_logMap e f) := by
  rw [formalLaurentLogDerivation_eq_stage38 q f,
    formalLaurentLogDerivation_eq_stage38 q (stage38_logMap e f), stage38_logMap_sourceEuler]

theorem formalCoverFieldMap_atInfinity (e : K →+* L) (q : ℕ) (f : (LaurentSeries K)[X]) :
    stage38_logMap e (formalInfinityLaurentLogDerivation q f) =
      formalInfinityLaurentLogDerivation q (stage38_logMap e f) := by
  change stage38_logMap e (-Polynomial.C (single (q : ℤ) (1 : K)) * formalLaurentLogDerivation q f) =
    -Polynomial.C (single (q : ℤ) (1 : L)) * formalLaurentLogDerivation q (stage38_logMap e f)
  rw [map_mul (stage38_logMap e), map_neg (stage38_logMap e), stage38_logMap_monomial,
    map_one e, formalCoverFieldMap_euler]

omit [CharZero K] [CharZero L] in
theorem formalCoverFieldMap_scalar (e : K →+* L) (c : K) :
    stage38_logMap e (algebraMap K (LaurentSeries K)[X] c) =
      algebraMap L (LaurentSeries L)[X] (e c) := by
  rw [formalLaurentLog_algebraMap, formalLaurentLog_algebraMap, stage38_logMap_monomial]

omit [CharZero K] [CharZero L] in
theorem formalCoverFieldMap_expansion (e : K →+* L) {q : ℕ} (hq : 0 < q)
    (f : LaurentSeries K) :
    stage38_laurentMap e (TateDisk.formalLaurentExpand K q hq f) =
      TateDisk.formalLaurentExpand L q hq (stage38_laurentMap e f) := by
  apply HahnSeries.ext
  funext n
  by_cases hn : n ∈ Set.range (fun j : ℤ => (q : ℤ) * j)
  · obtain ⟨j, rfl⟩ := hn
    rw [stage38_laurentMap_coeff, TateDisk.formalLaurentExpand_coeff_mul,
      TateDisk.formalLaurentExpand_coeff_mul, stage38_laurentMap_coeff]
  · rw [stage38_laurentMap_coeff, TateDisk.formalLaurentExpand_coeff_notin_range _ hq _ hn,
      TateDisk.formalLaurentExpand_coeff_notin_range _ hq _ hn, map_zero]

omit [CharZero K] [CharZero L] in
theorem formalCoverFieldMap_laurentPolynomial (e : K →+* L) (f : LaurentPolynomial K) :
    stage38_laurentMap e (laurentPolynomialToSeries f) =
      laurentPolynomialToSeries (mapLaurentPolynomialCoefficients e f) := by
  apply HahnSeries.ext
  funext n
  simp only [stage38_laurentMap_coeff, laurentPolynomialToSeries_coeff, mapLaurentPolynomialCoefficients_apply]

omit [CharZero K] [CharZero L] in
theorem formalCoverFieldMap_laurentPolynomialAtInfinity (e : K →+* L) (f : LaurentPolynomial K) :
    stage38_laurentMap e (laurentPolynomialToSeriesAtInfinity f) =
      laurentPolynomialToSeriesAtInfinity (mapLaurentPolynomialCoefficients e f) := by
  apply HahnSeries.ext
  funext n
  simp only [stage38_laurentMap_coeff, laurentPolynomialToSeriesAtInfinity_coeff,
    mapLaurentPolynomialCoefficients_apply]

end EValuesFactorization
