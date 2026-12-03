import EValuesFactorization.RationalFourierLogRow

/-! Finite-log source frames supply the degree bounds and independence used by the Fourier lift. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "P" => LaurentPolynomial K
local notation "S" => LaurentSeries K
local notation "L" => LaurentSeries (Polynomial K)

theorem logLaurentRowFunctional_single (y : ι → L) (i : ι) :
    logLaurentRowFunctional y (Pi.single i (1 : P)) = y i := by
  have h (v : ι → P) : logLaurentRowFunctional y v =
      ∑ j, logLaurentPolynomialEmbedding (v j) * y j := rfl
  rw [h]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
  · simp

/-- Pairing polynomial log entries with Laurent polynomials preserves finite
logarithmic degree in the coefficient-series realization. -/
theorem logLaurentRowFunctional_has_bounded_degree (p : ι → S[X]) (v : ι → P) :
    ∃ d : ℕ, ∀ n : ℤ,
      ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i)) v).coeff n).natDegree ≤ d := by
  let g : S[X] := ∑ i, Polynomial.C (laurentPolynomialToSeries (v i)) * p i
  have hg : logPolynomialToCoefficientSeries g =
      logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i)) v := by
    change logPolynomialToCoefficientSeries g =
      ∑ i, logLaurentPolynomialEmbedding (v i) * logPolynomialToCoefficientSeries (p i)
    simp only [g, map_sum, map_mul, logPolynomialToCoefficientSeries_C, logLaurentPolynomialEmbedding,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
    rfl
  refine ⟨g.natDegree, fun n => ?_⟩
  rw [← hg]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [logPolynomialToCoefficientSeries_double_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

/-- A source polynomial-log matrix invertible at log zero gives independent
normalized source functionals over the constant field. -/
theorem linearIndependent_logLaurentRowFunctionals_of_constantMatrix
    (p : Matrix ι ι (S[X])) (hp : IsUnit (p.map fun f => f.coeff 0)) :
    LinearIndependent K (fun j => logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j))) := by
  let s : ι → (ι → P) →ₗ[K] L := fun j =>
    logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j))
  change LinearIndependent K s
  refine (Fintype.linearIndependent_iff (R := K) (v := s)).mpr ?_
  intro c hc
  let Y := p.map fun f => f.coeff 0
  let d : ι → S := fun j => algebraMap K S (c j)
  have hProduct (x : S) (a : K) (n : ℤ) : (x * algebraMap K S a).coeff n = a * x.coeff n := by
    rw [mul_comm, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      smul_eq_mul]
  have hVec : Y *ᵥ d = 0 := by
    funext i
    apply HahnSeries.ext
    funext n
    have hEval : ∑ j, c j • logPolynomialToCoefficientSeries (p i j) = 0 := by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        s, logLaurentRowFunctional_single] using LinearMap.congr_fun hc (Pi.single i (1 : P))
    have hCoeff := congrArg (fun x : L => (x.coeff n).coeff 0) hEval
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, Polynomial.finset_sum_coeff,
      Polynomial.coeff_smul, smul_eq_mul, logPolynomialToCoefficientSeries_double_coeff,
      HahnSeries.coeff_zero, Polynomial.coeff_zero] at hCoeff
    simpa only [Matrix.mulVec, dotProduct, Y, Matrix.map_apply, d, HahnSeries.coeff_sum, hProduct,
      Pi.zero_apply, HahnSeries.coeff_zero] using hCoeff
  have hd : d = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hp) (hVec.trans (Matrix.mulVec_zero _).symm)
  intro j
  have hj : algebraMap K S (c j) = algebraMap K S 0 := by
    simpa only [d, Pi.zero_apply, map_zero] using congrFun hd j
  exact (algebraMap K S).injective hj

end EValuesFactorization
