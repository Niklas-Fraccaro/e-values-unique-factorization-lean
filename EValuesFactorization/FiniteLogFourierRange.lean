import EValuesFactorization.RationalFourierLogSolutions

/-! Bounded logarithmic solutions remain finite-log after rational localization. -/

noncomputable section

open StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "L" => LaurentSeries (Polynomial K)
local notation "P" => (K⸨X⸩)[X]

attribute [local instance] rationalFourierLogAlgebra

private def finiteLogFourierSubmodule : Submodule F L where
  carrier := Set.range (logPolynomialToCoefficientSeries (K := K))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro u v ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, map_add _ _ _⟩
  smul_mem' := by
    rintro c u ⟨p, rfl⟩
    refine ⟨Polynomial.C (rationalFourierExpansion c) * p, ?_⟩
    rw [map_mul, logPolynomialToCoefficientSeries_C]
    rfl

variable [CharZero K]

/-- Bounded logarithmic degree on the original Laurent functionals is enough
for every value of the rational Fourier solution to have a finite-log presentation. -/
theorem exists_logPolynomial_of_rationalFourierSolution
    (A : Matrix ι ι (LaurentPolynomial K)) (a : K) (ha : ∀ n : ℤ, a ≠ (n : K))
    (s : (ι → LaurentPolynomial K) →ₗ[K] L)
    (hs : ∀ v, ∃ d : ℕ, ∀ n : ℤ, ((s v).coeff n).natDegree ≤ d)
    (q : RationalFourierSpace A →ₗ[F] L)
    (hq : ∀ v, q ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) =
      fourierLogBlockEquiv a ha (s v)) :
    ∀ z, ∃ p : P, logPolynomialToCoefficientSeries p = q z := by
  let B := finiteLogFourierSubmodule (K := K)
  let m := (LinearMap.range (rationalFourierRelation A)).mkQ
  let f := B.mkQ.comp (q.comp m)
  have hf : f = 0 := rationalLaurentVectorMap_linearMap_ext f 0 fun v => by
    change B.mkQ (q (m (rationalLaurentVectorMap v))) = 0
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    change ∃ p : P, logPolynomialToCoefficientSeries p = q (m (rationalLaurentVectorMap v))
    rw [hq v]
    obtain ⟨d, hd⟩ := hs v
    let u := fourierLogBlockEquiv a ha (s v)
    have hDegree := fourierLogBlockEquiv_degree_bound a ha (s v) d hd
    have hUniform : HasUniformLogBound u (d + 1) := by
      intro n j hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact (hDegree n).trans_lt (by omega)
    exact ⟨finiteLogLaurentTranspose (d + 1) u,
      logPolynomialToCoefficientSeries_finiteLogLaurentTranspose (d + 1) u hUniform⟩
  intro z
  obtain ⟨v, rfl⟩ := (LinearMap.range (rationalFourierRelation A)).mkQ_surjective z
  exact (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.congr_fun hf v)

end EValuesFactorization
