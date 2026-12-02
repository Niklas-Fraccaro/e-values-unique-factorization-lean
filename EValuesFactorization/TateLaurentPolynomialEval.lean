import EValuesFactorization.LaurentMatrixNormalization
import EValuesFactorization.TateLaurentTaylor
import EValuesFactorization.ChristolFallingCoefficients

/-! Finite Laurent polynomials and their Euler derivatives on a punctured Tate disk. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped NNReal LaurentSeries PowerSeries Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- Euler differentiation of a finite Laurent polynomial is again finite. -/
def finiteLaurentEuler (p : LaurentPolynomial K) : LaurentPolynomial K :=
  Finsupp.onFinset p.support (fun n => (n : K) * p n) fun n h =>
    Finsupp.mem_support_iff.mpr (fun hn => h (by change (n : K) * p n = 0; rw [hn, mul_zero]))

theorem laurentPolynomialToSeries_finiteLaurentEuler (p : LaurentPolynomial K) :
    laurentPolynomialToSeries (finiteLaurentEuler p) = laurentEuler (laurentPolynomialToSeries p) := by
  ext n
  rw [laurentPolynomialToSeries_coeff, laurentEuler_coeff, laurentPolynomialToSeries_coeff]
  rfl

theorem ofPowerSeries_powerSeriesEuler (f : K⟦X⟧) :
    ofPowerSeries ℤ K (powerSeriesEuler f) = laurentEuler (ofPowerSeries ℤ K f) := by
  ext n
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [ofPowerSeries_apply_coeff, laurentEuler_coeff, ofPowerSeries_apply_coeff,
      coeff_powerSeriesEuler, Int.cast_natCast]
  · rw [powerSeries_laurent_coeff_neg _ _ (lt_of_not_ge hn), laurentEuler_coeff,
      powerSeries_laurent_coeff_neg _ _ (lt_of_not_ge hn), mul_zero]

namespace TateDisk

variable {L A : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  {r : ℝ≥0} [Fact (0 < r)] [CommRing A] [Algebra (TateDisk L r) A]
  [IsLocalization.Away (coordinate (K := L) r) A]

/-- Evaluating a finite Laurent polynomial at the coordinate uses its
actual inverse in the coordinate localization. -/
def laurentPolynomialEval (r : ℝ≥0) [Fact (0 < r)] (A : Type*) [CommRing A]
    [Algebra (TateDisk L r) A] [IsLocalization.Away (coordinate (K := L) r) A] :
    LaurentPolynomial L →+* A :=
  LaurentPolynomial.eval₂ ((algebraMap (TateDisk L r) A).comp (algebraMap L (TateDisk L r)))
    (laurentCoordinate (K := L) r A)

theorem laurentTaylor_comp_laurentPolynomialEval :
    (laurentTaylor (K := L) r A).comp (laurentPolynomialEval r A) =
      laurentPolynomialToSeries.toRingHom := by
  let e : A →+* L⸨X⸩ := laurentTaylor r A
  let f := laurentPolynomialEval (L := L) r A
  let ψ : LaurentPolynomial L →+* L⸨X⸩ := laurentPolynomialToSeries.toRingHom
  change e.comp f = ψ
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : L[X]))
  apply Polynomial.ringHom_ext
  · intro a
    change e (f (Polynomial.toLaurent (Polynomial.C a))) = ψ (Polynomial.toLaurent (Polynomial.C a))
    rw [Polynomial.toLaurent_C]
    have h : f (LaurentPolynomial.C a) =
        algebraMap (TateDisk L r) A (algebraMap L (TateDisk L r) a) := LaurentPolynomial.eval₂_C _ _ _
    rw [h, show e _ = powerToLaurentTaylor r (algebraMap L (TateDisk L r) a) from laurentTaylor_algebraMap r A _,
      powerToLaurentTaylor, RingHom.comp_apply, taylor_algebraMap, ofPowerSeries_C]
    change HahnSeries.C a = laurentPolynomialToSeries (LaurentPolynomial.C a)
    rw [LaurentPolynomial.C_eq_algebraMap, laurentPolynomialToSeries.commutes, LaurentSeries.algebraMap_apply]
  · change e (f (Polynomial.toLaurent Polynomial.X)) = ψ (Polynomial.toLaurent Polynomial.X)
    rw [Polynomial.toLaurent_X]
    have h : f (LaurentPolynomial.T 1) = (laurentCoordinate (K := L) r A : A) := by
      simpa only [pow_one] using (LaurentPolynomial.eval₂_T_n
        ((algebraMap (TateDisk L r) A).comp (algebraMap L (TateDisk L r) ))
        (laurentCoordinate (K := L) r A) 1)
    rw [h, laurentCoordinate_val, show e _ = powerToLaurentTaylor r (coordinate r) from
      laurentTaylor_algebraMap r A _, powerToLaurentTaylor_coordinate]
    exact (laurentPolynomialToSeries_single 1 1).symm

end TateDisk

end EValuesFactorization
