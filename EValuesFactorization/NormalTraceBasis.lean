import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Trace.Basic

/-! Normality from a fraction-field basis and its trace-dual family inside an integral algebra. -/

namespace EValuesFactorization

open scoped BigOperators

/-- If a basis of the fraction extension and all its trace-dual vectors lie in an
integral algebra over a normal base, then the integral algebra is normal. -/
theorem isIntegrallyClosed_of_integral_traceDual
    {R K S L ι : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [Algebra K L]
    [IsScalarTower R S L] [IsScalarTower R K L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) (v w : ι → S) (hv : ∀ i, b i = algebraMap S L (v i))
    (htrace : ∀ i j, Algebra.trace K L (algebraMap S L (w i) * b j) = if i = j then 1 else 0) :
    IsIntegrallyClosed S := by
  letI : FiniteDimensional K L := FiniteDimensional.of_fintype_basis b
  apply (isIntegrallyClosed_iff L).mpr
  intro z hz
  have hzR : IsIntegral R z := isIntegral_trans z hz
  have hcoord (i : ι) : Algebra.trace K L (algebraMap S L (w i) * z) = b.repr z i := by
    let f : L →ₗ[K] K := (Algebra.trace K L).comp (Algebra.lmul K L (algebraMap S L (w i)))
    have hf : f = b.coord i := by
      apply b.ext
      intro j
      change Algebra.trace K L (algebraMap S L (w i) * b j) = b.repr (b j) i
      rw [htrace, Basis.repr_self_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    exact LinearMap.congr_fun hf z
  have hCoeffIntegral (i : ι) : IsIntegral R (b.repr z i) := by
    rw [← hcoord]
    apply Algebra.isIntegral_trace
    exact ((Algebra.IsIntegral.isIntegral (R := R) (w i)).map (IsScalarTower.toAlgHom R S L)).mul hzR
  choose r hr using fun i => IsIntegrallyClosed.algebraMap_eq_of_integral (hCoeffIntegral i)
  refine ⟨∑ i, algebraMap R S (r i) * v i, ?_⟩
  rw [map_sum, ← b.sum_repr z]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L,
    hr i, ← hv i, Algebra.smul_def]

end EValuesFactorization
