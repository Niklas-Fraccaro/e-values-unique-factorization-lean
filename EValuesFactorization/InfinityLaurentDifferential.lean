import EValuesFactorization.InfinityLaurentEvaluation
import WideE.Laurent

/-! The original Laurent differential base embeds in the formal infinity chart. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {k α : Type*} [Field k]

local notation "B" => (LaurentSeries k)[X]

/-- Evaluate the original Laurent variable as the inverse ramified coordinate,
viewed as a constant polynomial in the formal logarithm. -/
def infinityLaurentLogEvaluation (q : ℕ) (hq : 0 < q) : LaurentPolynomial k →ₐ[k] B :=
  { (Polynomial.C : LaurentSeries k →+* B).comp (infinityLaurentEvaluation q hq) with
    commutes' := fun c => by
      change Polynomial.C (infinityLaurentEvaluation q hq (LaurentPolynomial.C c)) =
        algebraMap k B c
      rw [infinityLaurentEvaluation_C, IsScalarTower.algebraMap_apply k (LaurentSeries k) B]
      rfl }

set_option maxHeartbeats 850000 in
/-- The inverse-coordinate evaluation intertwines ordinary differentiation. -/
theorem infinityLaurentLogEvaluation_differential [CharZero k]
    (q : ℕ) (hq : 0 < q) (p : LaurentPolynomial k) :
    formalInfinityLaurentLogDerivation q (infinityLaurentLogEvaluation q hq p) =
      infinityLaurentLogEvaluation q hq (WideE.laurentDerivation p) := by
  let e := infinityLaurentLogEvaluation (k := k) q hq
  let D := formalInfinityLaurentLogDerivation (k := k) q
  have hEuler : laurentEuler (single (-(q : ℤ)) (1 : k)) = single (-(q : ℤ)) (-(q : k)) := by
    apply HahnSeries.ext
    funext j
    rw [laurentEuler_coeff, coeff_single, coeff_single]
    split_ifs with h
    · rw [h, Int.cast_neg, Int.cast_natCast, mul_one]
    · rw [mul_zero]
  have hReciprocal :
      formalLaurentLogDerivation q (Polynomial.C (single (-(q : ℤ)) (1 : k))) =
        -Polynomial.C (single (-(q : ℤ)) (1 : k)) := by
    change algebraMap k B ((q : k)⁻¹) *
      logPolynomialEuler (q : k) (Polynomial.C (single (-(q : ℤ)) (1 : k))) = _
    have hNeg : single (-(q : ℤ)) (-1 : k) = -single (-(q : ℤ)) (1 : k) := by
      apply HahnSeries.ext
      funext j
      by_cases hj : j = -(q : ℤ) <;> simp [coeff_single, hj]
    rw [logPolynomialEuler_C, hEuler, formalLaurentLog_algebraMap, ← Polynomial.C_mul,
      single_mul_single, zero_add, mul_neg, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'),
      hNeg, Polynomial.C_neg]
  have hT : D (e (LaurentPolynomial.T 1)) = 1 := by
    change D (Polynomial.C (infinityLaurentEvaluation q hq (LaurentPolynomial.T 1))) = 1
    rw [infinityLaurentEvaluation_T, mul_one]
    change -Polynomial.C (single (q : ℤ) (1 : k)) *
      formalLaurentLogDerivation q (Polynomial.C (single (-(q : ℤ)) (1 : k))) = 1
    rw [hReciprocal]
    calc
      _ = Polynomial.C (single (q : ℤ) (1 : k)) *
          Polynomial.C (single (-(q : ℤ)) (1 : k)) := neg_mul_neg _ _
      _ = 1 := by rw [← Polynomial.C_mul, single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one, Polynomial.C_1]
  rw [WideE.laurentDerivation_chain e D, hT, one_mul]

theorem infinityLaurentLogEvaluation_injective (q : ℕ) (hq : 0 < q) :
    Function.Injective (infinityLaurentLogEvaluation (k := k) q hq) := by
  intro p r h
  have hr := Polynomial.C_injective h
  change TateDisk.formalLaurentExpand k q hq (laurentPolynomialToSeries (LaurentPolynomial.invert p)) =
    TateDisk.formalLaurentExpand k q hq (laurentPolynomialToSeries (LaurentPolynomial.invert r)) at hr
  apply LaurentPolynomial.invert.injective
  apply laurentPolynomialToSeries_injective
  apply HahnSeries.ext
  funext n
  simpa only [TateDisk.formalLaurentExpand_coeff_mul] using
    congrArg (fun f : LaurentSeries k => f.coeff ((q : ℤ) * n)) hr

/-- The original Laurent differential base has phase zero. -/
def infinityPhaseBaseEvaluation (q : ℕ) (hq : 0 < q) :
    LaurentPolynomial k →ₐ[k] LaurentLattice α B :=
  AddMonoidAlgebra.singleZeroAlgHom.comp (infinityLaurentLogEvaluation q hq)

theorem infinityPhaseBaseEvaluation_injective (q : ℕ) (hq : 0 < q) :
    Function.Injective (infinityPhaseBaseEvaluation (k := k) (α := α) q hq) :=
  (Finsupp.single_injective 0).comp (infinityLaurentLogEvaluation_injective q hq)

set_option maxHeartbeats 850000 in
theorem infinityPhaseBaseEvaluation_differential [CharZero k] (q : ℕ) (hq : 0 < q)
    (w : (α →₀ ℤ) →+ k) (p : LaurentPolynomial k) :
    phaseDerivation (formalInfinityLaurentLogDerivation q) w (infinityPhaseBaseEvaluation q hq p) =
      infinityPhaseBaseEvaluation q hq (WideE.laurentDerivation p) := by
  change phaseDerivation (formalInfinityLaurentLogDerivation q) w
      (AddMonoidAlgebra.single 0 (infinityLaurentLogEvaluation q hq p)) =
    AddMonoidAlgebra.single 0 (infinityLaurentLogEvaluation q hq (WideE.laurentDerivation p))
  rw [phaseDerivation_single, map_zero]
  simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, infinityLaurentLogEvaluation_differential]

end EValuesFactorization
