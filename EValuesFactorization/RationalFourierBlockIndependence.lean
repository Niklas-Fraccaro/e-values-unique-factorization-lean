import EValuesFactorization.RationalFourierRamifiedSolution

/-! Independence of the original logarithmic rows survives the Fourier transform. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K ι b : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype b]

local notation "F" => RatFunc K
local notation "V" => ι → LaurentPolynomial K
local notation "P" => (K⸨X⸩)[X]
local notation "L" => LaurentSeries (Polynomial K)
local notation "E" => RatFunc (LaurentSeries K)

private theorem sum_ground_multiply_of_sum_linearMap_eq_zero
    {E₀ W : Type*} [Field E₀] [Algebra K E₀] [Algebra F E₀] [IsScalarTower K F E₀]
    [AddCommGroup W] [Module F W] (Q : ι → W →ₗ[F] E₀) (c : ι → K)
    (h : ∑ j, c j • Q j = 0) (v : W) :
    ∑ j, algebraMap K E₀ (c j) * Q j v = 0 := by
  have hEval := LinearMap.congr_fun h v
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Algebra.smul_def] using hEval

private def sumClassLogPolynomials (classOf : ι → b) [DecidableEq b] (c : ι → K) (p : ι → P) (k : b) : P :=
  ∑ j ∈ Finset.univ.filter (fun j => classOf j = k), Polynomial.C (single (0 : ℤ) (c j)) * p j

private theorem sumClassLogPolynomials_eq_zero [DecidableEq b]
    (n : ℕ) (hn : n ≠ 0) (classOf : ι → b) (m : b → ℤ)
    (hm : Function.Injective fun k => m k % (n : ℤ))
    (c : ι → K) (p : ι → P) (y : ι → E)
    (hY : ∀ j, y j = ramifiedFourierLogBlock n hn (m (classOf j)) (p j))
    (hSum : ∑ j, algebraMap K E (c j) * y j = 0) :
    ∀ k, sumClassLogPolynomials classOf c p k = 0 := by
  let e (j : ι) : E := algebraMap K E (c j) * y j
  have hTerm (k : b) : ramifiedFourierLogBlock n hn (m k) (sumClassLogPolynomials classOf c p k) =
      ∑ j ∈ Finset.univ.filter (fun j => classOf j = k), e j := by
    rw [sumClassLogPolynomials, ramifiedFourierLogBlock_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hClass : classOf j = k := (Finset.mem_filter.mp hj).2
    rw [← hClass, ramifiedFourierLogBlock_constant_mul, ← hY j]
  apply (sum_ramifiedFourierLogBlock_eq_zero_iff n hn m hm (sumClassLogPolynomials classOf c p)).mp
  simp only [hTerm]
  exact (Finset.sum_fiberwise Finset.univ classOf e).trans hSum

private theorem coefficient_eq_zero_of_independent_sum {M : Type*} [AddCommGroup M] [Module K M]
    (s : ι → M) (hs : LinearIndependent K s) (B : Finset ι) (c : ι → K)
    (h : ∑ i ∈ B, c i • s i = 0) {j : ι} (hj : j ∈ B) :
    c j = 0 := by
  let f (i : ι) := if i ∈ B then c i else 0
  have hSum : ∑ i, f i • s i = 0 := by
    have hFilter : Finset.univ.filter (fun i => i ∈ B) = B := by ext i; simp
    simpa only [f, ite_smul, zero_smul, ← Finset.sum_filter, hFilter] using h
  have hZero := (Fintype.linearIndependent_iff (R := K) (v := s)).mp hs f hSum j
  simpa only [f, if_pos hj] using hZero

private theorem sumClassCoefficientSeries_eq_zero [DecidableEq b]
    (classOf : ι → b) (c : ι → K) (p : ι → P) (k : b)
    (h : sumClassLogPolynomials classOf c p k = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => classOf i = k), c i • logPolynomialToCoefficientSeries (p i) = 0 := by
  have hCoeff := congrArg (logPolynomialToCoefficientSeries (K := K)) h
  simpa only [sumClassLogPolynomials, map_sum, map_mul, logPolynomialToCoefficientSeries_C,
    logLaurentCoefficientMap_single, map_zero, laurentCoefficient_smul_eq_mul] using hCoeff

private theorem eq_zero_of_transformed_fiber_sums {M W : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [DecidableEq b]
    (classOf : ι → b) (Ftr : b → M ≃ₗ[K] M)
    (s : ι → W →ₗ[K] M) (hs : LinearIndependent K s) (c : ι → K)
    (hClass : ∀ (v : W) (k : b),
      ∑ i ∈ Finset.univ.filter (fun i => classOf i = k), c i • Ftr (classOf i) (s i v) = 0) :
    ∀ j, c j = 0 := by
  intro j
  let k := classOf j
  let B := Finset.univ.filter (fun i => classOf i = k)
  have hZero : ∑ i ∈ B, c i • s i = 0 := by
    apply LinearMap.ext
    intro v
    apply (Ftr k).injective
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_sum, map_smul, map_zero]
    exact (Finset.sum_congr rfl (fun i hi => by rw [show classOf i = k from (Finset.mem_filter.mp hi).2])).trans
      (hClass v k)
  have hj : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact coefficient_eq_zero_of_independent_sum s hs B c hZero hj

/-- Separate the classes in a common ramified field, then invert the
Fourier transform within each class. Independence can be checked on the
original Laurent solution functionals over the constant field. -/
theorem linearIndependent_ramifiedFourierSolutions [hAlgebra : Algebra F E]
    [@IsScalarTower K F E (@Algebra.toSMul K F _ _ inferInstance)
      (@Algebra.toSMul F E _ _ hAlgebra) (@Algebra.toSMul K E _ _ inferInstance)]
    (A : Matrix ι ι (LaurentPolynomial K)) (n : ℕ) (hn : n ≠ 0)
    (classOf : ι → b) (m : b → ℤ) (hm : Function.Injective fun k => m k % (n : ℤ))
    (a : b → K)
    (noninteger : ∀ k : b, ∀ j : ℤ, a k ≠ (j : K))
    (s : ι → V →ₗ[K] L) (hs : LinearIndependent K s)
    (Q : ι → RationalFourierSpace A →ₗ[F] E) (p : ι → V → P)
    (hp : ∀ j v, logPolynomialToCoefficientSeries (p j v) =
      fourierLogBlockEquiv (a (classOf j)) (noninteger (classOf j)) (s j v))
    (hQ : ∀ j v, Q j ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) =
      ramifiedFourierLogBlock n hn (m (classOf j)) (p j v)) :
    LinearIndependent K Q := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let loc : V → RationalFourierSpace A := fun v =>
    (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)
  apply eq_zero_of_transformed_fiber_sums classOf
    (fun k => fourierLogBlockEquiv (a k) (noninteger k)) s hs c
  intro v k
  have hBlock := sumClassLogPolynomials_eq_zero n hn classOf m hm c (fun j => p j v) (fun j => Q j (loc v))
    (fun j => hQ j v) (sum_ground_multiply_of_sum_linearMap_eq_zero Q c hc (loc v))
  have hSum := sumClassCoefficientSeries_eq_zero classOf c (fun j => p j v) k (hBlock k)
  simpa only [hp] using hSum

end EValuesFactorization
