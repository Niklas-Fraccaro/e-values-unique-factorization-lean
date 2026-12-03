import EValuesFactorization.FormalLaurentCoefficientBaseChange
import EValuesFactorization.TameCoverLaurentCoordinates

/-! Finite Laurent–log normalizing matrices remain analytic after coefficient extension. -/

noncomputable section

open scoped LaurentSeries Matrix NNReal Polynomial

namespace EValuesFactorization

open LaurentPolynomial StrictEUnit

variable {K L : Type*} [Field K] [Field L]

private def laurentPolynomialVariableUnits : Multiplicative ℤ →* (LaurentPolynomial L)ˣ :=
  MonoidHom.toHomUnits {
    toFun n := T n.toAdd
    map_one' := T_zero
    map_mul' n m := T_add n.toAdd m.toAdd }

/-- Extend the scalar coefficients of a Laurent polynomial and keep its variable fixed. -/
def laurentPolynomialCoefficientMap (f : K →+* L) : LaurentPolynomial K →+* LaurentPolynomial L :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f)
    (laurentPolynomialVariableUnits (Multiplicative.ofAdd 1))

private theorem laurentPolynomialCoefficientMap_toSeries (f : K →+* L) (x : LaurentPolynomial K) :
    laurentPolynomialToSeries (laurentPolynomialCoefficientMap f x) =
      laurentSeriesMap f (laurentPolynomialToSeries x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | C_mul_T n c =>
      have hT : ((laurentPolynomialVariableUnits (L := L) (Multiplicative.ofAdd 1) ^ n :
          (LaurentPolynomial L)ˣ) : LaurentPolynomial L) = T n := by
        rw [← map_zpow, ← Int.ofAdd_mul, one_mul]
        rfl
      rw [laurentPolynomialCoefficientMap, LaurentPolynomial.eval₂_C_mul_T,
        RingHom.comp_apply, hT, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
        laurentPolynomialToSeries_single, laurentPolynomialToSeries_single, laurentSeriesMap_single]

theorem formalBaseEmbedding_coefficientMap (f : K →+* L) (x : LaurentLogBase K) :
    formalBaseEmbedding (x.map (laurentPolynomialCoefficientMap f)) =
      formalRatFuncCoefficientMap f (formalBaseEmbedding x) := by
  change algebraMap (L⸨X⸩)[X] (RatFunc L⸨X⸩)
      ((x.map (laurentPolynomialCoefficientMap f)).map laurentPolynomialToSeries.toRingHom) =
    formalRatFuncCoefficientMap f
      (algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩) (x.map laurentPolynomialToSeries.toRingHom))
  rw [formalRatFuncCoefficientMap_algebraMap]
  apply congrArg (algebraMap (L⸨X⸩)[X] (RatFunc L⸨X⸩))
  ext i
  simp only [formalLaurentLogMap_apply, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, laurentPolynomialCoefficientMap_toSeries]

theorem formalRatFuncCoefficientMap_scalar {L : Type*} [Field L] [Algebra K L] (a : K) :
    formalRatFuncCoefficientMap (algebraMap K L) (algebraMap K (RatFunc K⸨X⸩) a) =
      algebraMap L (RatFunc L⸨X⸩) (algebraMap K L a) := by
  rw [← seriesRationalScalar_eq_algebraMap, ← seriesRationalScalar_eq_algebraMap]
  unfold seriesRationalScalar
  rw [formalRatFuncCoefficientMap_algebraMap, formalLaurentLogMap_apply, Polynomial.map_C,
    laurentSeriesMap_single]

namespace TateDisk

/-- Every finite Laurent–log matrix factor over the original coefficient
field has an analytic realization as a unit over the extended disk. -/
theorem exists_laurentLogBaseUnit_toDisk_of_coefficients
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {r : ℝ≥0} [Fact (0 < r)]
    (A : Type*) [CommRing A] [Algebra (TateDisk E r) A] [Algebra E A]
    [IsScalarTower E (TateDisk E r) A] [IsLocalization.Away (coordinate (K := E) r) A]
    (f : K →+* E) {ι : Type*} [Fintype ι] [DecidableEq ι] (W : (Matrix ι ι (LaurentLogBase K))ˣ) :
    ∃ V : (Matrix ι ι A[X])ˣ,
      V.val.map (laurentLogTaylor (K := E) r A) =
        W.val.map ((formalRatFuncCoefficientMap f).comp formalBaseEmbedding.toRingHom) := by
  let g := Polynomial.mapRingHom (laurentPolynomialCoefficientMap f)
  let W' := Units.map g.mapMatrix.toMonoidHom W
  obtain ⟨V, hV⟩ := exists_laurentLogBaseUnit_toDisk (K := E) (r := r) A W'
  refine ⟨V, hV.trans ?_⟩
  exact Matrix.ext fun i j => formalBaseEmbedding_coefficientMap f (W.val i j)

end TateDisk

end EValuesFactorization
