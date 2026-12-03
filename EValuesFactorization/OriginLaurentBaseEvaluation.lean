import EValuesFactorization.InfinityLaurentEvaluation
import Stage17RamifiedLaurentCoefficients

/-! The marked finite Laurent base has its literal ramified Taylor evaluation. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "L" => LaurentSeries K
local notation "B" => Polynomial L
local notation "R" => LaurentPolynomial K

set_option maxHeartbeats 1300000 in
/-- The marked Laurent base pullback agrees with the literal Laurent-series
substitution, before passing to the logarithmic fraction field. -/
theorem originLaurentBaseEvaluation_pullback {q : ℕ} (hq : 0 < q) (p : R) :
    laurentLogToSeriesPolynomial (stage17_laurentBasePullback K q p) =
      Polynomial.C (TateDisk.formalLaurentExpand K q hq (laurentPolynomialToSeries p)) := by
  let e := TateDisk.formalLaurentExpand K q hq
  let f := (laurentLogToSeriesPolynomial (k := K)).comp (stage17_laurentBasePullback K q)
  let g := (Polynomial.C : L →+* B).comp (e.comp (laurentPolynomialToSeries (k := K)).toRingHom)
  have hSingle (i : ℤ) (c : K) : e (single i c) = single ((q : ℤ) * i) c := by
    change TateDisk.formalLaurentExpand K q hq (single i c) = _
    rw [TateDisk.formalLaurentExpand]
    exact HahnSeries.embDomain_single
  have hC (a : K) : f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a) := by
    change (Polynomial.C (LaurentPolynomial.eval₂ LaurentPolynomial.C (stage17_laurentCoordinateUnit K ^ q)
        (LaurentPolynomial.C a))).map laurentPolynomialToSeries.toRingHom =
      Polynomial.C (e (laurentPolynomialToSeries (LaurentPolynomial.C a)))
    rw [LaurentPolynomial.eval₂_C, Polynomial.map_C]
    change Polynomial.C (laurentPolynomialToSeries (AddMonoidAlgebra.single 0 a)) =
      Polynomial.C (e (laurentPolynomialToSeries (AddMonoidAlgebra.single 0 a)))
    rw [laurentPolynomialToSeries_single, hSingle, mul_zero]
  have hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1) := by
    change (Polynomial.C (LaurentPolynomial.eval₂ LaurentPolynomial.C (stage17_laurentCoordinateUnit K ^ q)
        (LaurentPolynomial.T (1 : ℕ)))).map laurentPolynomialToSeries.toRingHom =
      Polynomial.C (e (laurentPolynomialToSeries (LaurentPolynomial.T 1)))
    rw [LaurentPolynomial.eval₂_T_n, pow_one, Units.val_pow_eq_pow_val, stage17_laurentCoordinateUnit_val,
      LaurentPolynomial.T_pow, mul_one, Polynomial.map_C]
    change Polynomial.C (laurentPolynomialToSeries (AddMonoidAlgebra.single (q : ℤ) 1)) =
      Polynomial.C (e (laurentPolynomialToSeries (AddMonoidAlgebra.single 1 1)))
    rw [laurentPolynomialToSeries_single, laurentPolynomialToSeries_single, hSingle, mul_one]
  have hInv : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
    have hProd : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : R) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have hf : f (LaurentPolynomial.T (-1)) * g (LaurentPolynomial.T 1) = 1 := by
      rw [← hT, ← map_mul, hProd, map_one]
    have hg : g (LaurentPolynomial.T (-1)) * g (LaurentPolynomial.T 1) = 1 := by
      rw [← map_mul, hProd, map_one]
    have hUnit : IsUnit (LaurentPolynomial.T 1 : R) := LaurentPolynomial.isUnit_T 1
    exact (hUnit.map g).mul_right_cancel (hf.trans hg.symm)
  change f p = g p
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hr => simpa only [map_add, hp, hr]
  | h_C_mul_T n a ih => rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul f, map_mul g, ih, hT]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul f, map_mul g, ih, hInv]

/-- Ordinary derivative companion matrices appear transposed in the cover
arithmetic, and multiply by the original coordinate at the origin. -/
theorem originEulerMatrix_of_ordinaryCoverConnection {ι : Type*} (A : Matrix ι ι R) :
    (single (1 : ℤ) (1 : K) : L) •
        (((((LaurentPolynomial.T (-1) : R) • A)ᵀ).map laurentPolynomialToSeries)ᵀ) =
      A.map laurentPolynomialToSeries := by
  have hUnit : (single (1 : ℤ) (1 : K) : L) * laurentPolynomialToSeries (LaurentPolynomial.T (-1)) = 1 := by
    change single (1 : ℤ) (1 : K) * laurentPolynomialToSeries
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : K)) = 1
    rw [laurentPolynomialToSeries_single, HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one]
  apply Matrix.ext
  intro i j
  change (single (1 : ℤ) (1 : K) : L) *
    laurentPolynomialToSeries ((LaurentPolynomial.T (-1) : R) * A i j) = laurentPolynomialToSeries (A i j)
  rw [map_mul, ← mul_assoc, hUnit, one_mul]

end EValuesFactorization
