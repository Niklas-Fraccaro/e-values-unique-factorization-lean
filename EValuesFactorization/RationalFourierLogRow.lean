import EValuesFactorization.RationalFourierHorizontal

/-! A logarithmic solution row of the Laurent matrix yields a horizontal Fourier functional. -/

noncomputable section

open HahnSeries StrictEUnit LaurentPolynomial
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries (Polynomial K)
local notation "P" => LaurentPolynomial K

attribute [local instance] rationalFourierLogAlgebra

/-- Include the original Laurent polynomials as log-free coefficient series. -/
def logLaurentPolynomialEmbedding : P →+* L :=
  logLaurentCoefficientMap.comp laurentPolynomialToSeries.toRingHom

private theorem logLaurentPolynomialEmbedding_C (c : K) :
    logLaurentPolynomialEmbedding (LaurentPolynomial.C c) = single (0 : ℤ) (Polynomial.C c) := by
  change logLaurentCoefficientMap (laurentPolynomialToSeries (LaurentPolynomial.C c)) = _
  rw [LaurentPolynomial.C_eq_algebraMap, laurentPolynomialToSeries.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, logLaurentCoefficientMap_single]

/-- Pair the original Laurent coordinates with a row of logarithmic solutions. -/
def logLaurentRowFunctional (y : ι → L) : (ι → P) →ₗ[K] L where
  toFun v := ∑ i, logLaurentPolynomialEmbedding (v i) * y i
  map_add' v w := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    have h (p : P) : logLaurentPolynomialEmbedding (c • p) =
        single (0 : ℤ) (Polynomial.C c) * logLaurentPolynomialEmbedding p := by
      rw [LaurentPolynomial.smul_eq_C_mul, map_mul, logLaurentPolynomialEmbedding_C]
    simp only [Pi.smul_apply, RingHom.id_apply, h, laurentCoefficient_smul_eq_mul, Finset.mul_sum,
      mul_assoc]

theorem logLaurentRowFunctional_coordinate (y : ι → L) (v : ι → P) :
    logLaurentRowFunctional y (laurentCoordinateOperator v) = logTargetX (logLaurentRowFunctional y v) := by
  let e := logLaurentPolynomialEmbedding (K := K)
  have hX : e (T 1 : P) = single (1 : ℤ) (1 : Polynomial K) := by
    change logLaurentCoefficientMap (laurentPolynomialToSeries (T 1 : P)) = _
    rw [show laurentPolynomialToSeries (T 1 : P) = single (1 : ℤ) (1 : K) from
      laurentPolynomialToSeries_single 1 1, logLaurentCoefficientMap_single, map_one]
  have hRow (w : ι → P) : logLaurentRowFunctional y w = ∑ i, e (w i) * y i := rfl
  have hCoord (i : ι) : laurentCoordinateOperator v i = T 1 * v i := rfl
  simp only [hRow, hCoord, logTargetX]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [e.map_mul, hX, mul_assoc]

private theorem logLaurentOrdinaryDerivative_mul (a : K) (p : P) (y : L) :
    generalizedLogOrdinaryDerivative a (logLaurentPolynomialEmbedding p * y) =
      logLaurentPolynomialEmbedding (finiteLaurentDerivation p) * y +
        logLaurentPolynomialEmbedding p * generalizedLogOrdinaryDerivative a y := by
  change generalizedLogOrdinaryDerivative a (logLaurentCoefficientMap (laurentPolynomialToSeries p) * y) = _
  rw [generalizedLogOrdinaryDerivative_logfree_mul, ← laurentPolynomialToSeries_finiteLaurentDerivation]
  rfl

private theorem sum_laurentRow_mulVec (e : P →+* L) (A : Matrix ι ι P) (v : ι → P) (y : ι → L) :
    (∑ i, e ((A *ᵥ v) i) * y i) = ∑ i, e (v i) * (y ᵥ* A.map e) i := by
  simpa only [← mul_comm (y _), ← mul_comm ((y ᵥ* A.map e) _), RingHom.map_mulVec] using
    (Matrix.dotProduct_mulVec y (A.map e) (e ∘ v))

private theorem logLaurentRowFunctional_ordinaryDerivative
    (A : Matrix ι ι P) (a : K) (y : ι → L)
    (hy : ∀ i, generalizedLogOrdinaryDerivative a (y i) = (y ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (v : ι → P) : logLaurentRowFunctional y (laurentConnectionOperator A v) =
      generalizedLogOrdinaryDerivative a (logLaurentRowFunctional y v) := by
  let e := logLaurentPolynomialEmbedding (K := K)
  let D := generalizedLogOrdinaryDerivativeAdd a
  change (∑ i, e (laurentConnectionOperator A v i) * y i) = D (∑ i, e (v i) * y i)
  calc
    _ = (∑ i, e (finiteLaurentDerivation (v i)) * y i) + (∑ i, e ((A *ᵥ v) i) * y i) := by
      simp only [laurentConnectionOperator_apply, map_add, add_mul, Finset.sum_add_distrib]
    _ = (∑ i, e (finiteLaurentDerivation (v i)) * y i) + (∑ i, e (v i) * (y ᵥ* A.map e) i) := by
      rw [sum_laurentRow_mulVec]
    _ = _ := by
      rw [map_sum]
      simp only [show ∀ z, D z = generalizedLogOrdinaryDerivative a z from fun _ => rfl,
        logLaurentOrdinaryDerivative_mul, hy, Finset.sum_add_distrib, e]

/-- A solution row of the Laurent matrix equation has a unique horizontal
Fourier functional on the rational quotient. -/
theorem existsUnique_rationalFourier_of_logRow
    (A : Matrix ι ι P) (a : K) (ha : ∀ n : ℤ, a ≠ (n : K))
    (y : ι → L) (hy : ∀ i, generalizedLogOrdinaryDerivative a (y i) =
      (y ᵥ* A.map logLaurentPolynomialEmbedding) i) :
    ∃! q : RationalFourierSpace A →ₗ[RatFunc K] L,
      (∀ v, q ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) =
        fourierLogBlockEquiv a ha (logLaurentRowFunctional y v)) ∧
      ∀ z, q (rationalFourierDifferentiation A z) = reciprocalLogSeriesDerivative a (q z) := by
  let s := logLaurentRowFunctional y
  obtain ⟨q, hq, hUnique⟩ := existsUnique_rationalFourier_logSolution A a ha s fun v =>
    (logLaurentRowFunctional_ordinaryDerivative A a y hy v).trans (neg_neg _).symm
  exact ⟨q, ⟨hq, rationalFourier_logSolution_horizontal A a ha s (logLaurentRowFunctional_coordinate y) q hq⟩,
    fun q' hq' => hUnique q' hq'.1⟩

end EValuesFactorization
