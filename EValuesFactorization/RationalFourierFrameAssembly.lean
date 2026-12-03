import EValuesFactorization.RationalFourierBlockIndependence
import EValuesFactorization.RationalFourierFundamentalMatrix
import EValuesFactorization.RationalFourierSourceFrame

/-! Assemble a fundamental matrix of the actual Fourier quotient from the source logarithmic frame. -/

noncomputable section

open StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι b : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype b]

local notation "F" => RatFunc K
local notation "V" => ι → LaurentPolynomial K
local notation "P" => (K⸨X⸩)[X]
local notation "L" => LaurentSeries (Polynomial K)
local notation "E" => RatFunc (LaurentSeries K)

attribute [local instance] rationalFourierLogAlgebra

/-- A source polynomial-log frame with nonintegral exponents in distinct
classes yields an invertible fundamental matrix of the rank-preserving
rational Fourier quotient. Its functionals use the original transformed rows. -/
theorem exists_ramifiedFourier_fundamentalMatrix_of_logFrame
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (n : ℕ) (hn : n ≠ 0) (classOf : ι → b) (m : b → ℤ)
    (hm : Function.Injective fun k => m k % (n : ℤ))
    (a : b → K) (ha : ∀ k, (m k : K) / (n : K) = a k)
    (noninteger : ∀ k : b, ∀ j : ℤ, a k ≠ (j : K))
    (p : Matrix ι ι P) (hp : IsUnit (p.map fun f => f.coeff 0))
    (hSolution : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j))
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i) :
    letI : Algebra F E := ramifiedFourierAlgebra n hn
    ∃ (Q : ι → RationalFourierSpace A →ₗ[F] E)
      (basis : Basis ι F (RationalFourierSpace A)) (Y : (Matrix ι ι E)ˣ),
      (∀ i, ∃ v : V,
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      (∀ j v (f : P), logPolynomialToCoefficientSeries f =
        fourierLogBlockEquiv (a (classOf j)) (noninteger (classOf j))
          (logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v) →
        Q j ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) =
          ramifiedFourierLogBlock n hn (m (classOf j)) f) ∧
      (∀ j z, ∃ f : P, Q j z = ramifiedFourierLogBlock n hn (m (classOf j)) f) ∧
      (∀ i j, Y.val i j = Q j (basis i)) ∧
      Y.val.map (ramifiedFourierDerivation n hn) = Matrix.of (fun i l => algebraMap F E
        (basis.repr (rationalFourierDifferentiation A (basis i)) l)) * Y.val := by
  letI : Algebra F E := ramifiedFourierAlgebra n hn
  letI := ramifiedFourierAlgebra_isScalarTower (K := K) n hn
  letI : FiniteDimensional F (RationalFourierSpace A) := hRank.1
  let y (j : ι) : ι → L := fun i => logPolynomialToCoefficientSeries (p i j)
  let s (j : ι) : V →ₗ[K] L := logLaurentRowFunctional (y j)
  choose q hq hD using fun j => (existsUnique_rationalFourier_of_logRow A (a (classOf j))
    (noninteger (classOf j)) (y j) (hSolution j)).exists
  have hRange (j : ι) := exists_logPolynomial_of_rationalFourierSolution A (a (classOf j))
    (noninteger (classOf j)) (s j) (logLaurentRowFunctional_has_bounded_degree (fun i => p i j)) (q j) (hq j)
  choose Q hReal hHorizontal using fun j =>
    exists_ramifiedFourierSolution A n hn (m (classOf j)) (a (classOf j)) (ha (classOf j)) (q j)
      (hRange j) (hD j)
  let loc : V → RationalFourierSpace A := fun v =>
    (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)
  choose U hU using fun j v => hRange j (loc v)
  have hIndependent : LinearIndependent K Q :=
    linearIndependent_ramifiedFourierSolutions A n hn classOf m hm a noninteger s
      (linearIndependent_logLaurentRowFunctionals_of_constantMatrix p hp) Q U
      (fun j v => (hU j v).trans (hq j v)) (fun j v => hReal j (loc v) (U j v) (hU j v))
  obtain ⟨basis, Y, hLaurent, hBasis, hMatrix⟩ := exists_rationalFourier_fundamentalMatrix A hRank.2
    (ramifiedFourierDerivation n hn) (fun x => (ramifiedFourierDerivation_constants n hn x).mp)
    Q hIndependent hHorizontal
  refine ⟨Q, basis, Y, hLaurent, fun j v f hf => hReal j (loc v) f (hf.trans (hq j v).symm), ?_, hBasis, hMatrix⟩
  intro j z
  obtain ⟨f, hf⟩ := hRange j z
  exact ⟨f, hReal j z f hf⟩

end EValuesFactorization
