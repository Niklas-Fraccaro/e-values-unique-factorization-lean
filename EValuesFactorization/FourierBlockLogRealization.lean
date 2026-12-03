import EValuesFactorization.FourierBlockRadius
import EValuesFactorization.FourierLogBlockEquiv
import EValuesFactorization.LaplaceCoefficientArithmetic

/-! The factorial-free Fourier Pochhammer action on the formal logarithmic modes. -/

noncomputable section

open HahnSeries Matrix Polynomial StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

/-- In the dependency's signed inverse Laplace convention, the recovered logarithmic
coefficient maps back to the signed source mode under the rising Pochhammer operator. -/
theorem generalizedLogLaplaceSeries_rising_source_mode (a : K)
    (ha : ∀ n : ℕ, a + (n + 1 : ℕ) ≠ 0) (u : K[X]⸨X⸩) (n : ℕ) :
    shiftedPolynomialDifferentialOperator (a + 1) (ascPochhammer K n)
      ((generalizedLogLaplaceSeries a ha u).coeff (n : ℤ)) =
        (-1 : K) ^ n • u.coeff ((n : ℤ) + 1) := by
  let D := shiftedPolynomialDifferentialOperator (a + 1) (ascPochhammer K n)
  have hD : shiftedPolynomialDifferentialOperator (a + 1)
      (Polynomial.C ((n.factorial : K)⁻¹) * ascPochhammer K n) =
      (n.factorial : K)⁻¹ • D := by
    unfold D shiftedPolynomialDifferentialOperator
    rw [map_mul, aeval_C, ← Algebra.smul_def]
  have hInv := factorialLogMixing_rising_inverse a ha n (u.coeff ((n : ℤ) + 1))
  rw [hD, LinearMap.smul_apply, factorialLogMixing, map_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul] at hInv
  rw [generalizedLogLaplaceSeries_coeff]
  change D (((-1 : K) ^ (n : ℤ)) • logMixingForward a n (u.coeff ((n : ℤ) + 1))) = _
  rw [zpow_natCast, map_smul, hInv]

omit [CharZero K] in
private theorem vecMul_smul_matrix {ι : Type*} [Fintype ι]
    (v : ι → K) (a : K) (B : Matrix ι ι K) : v ᵥ* (a • B) = a • (v ᵥ* B) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [CharZero K] in
/-- A row-coordinate map that intertwines the log derivative with right multiplication
also intertwines every polynomial in their shifted operators. -/
theorem rowLog_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] K[X]) (N : Matrix ι ι K)
    (hJ : ∀ v, J (v ᵥ* N) = (J v).derivative) (c : K) (P : K[X]) (v : ι → K) :
    J (v ᵥ* aeval (N + c • 1) P) =
      shiftedPolynomialDifferentialOperator c P (J v) := by
  let A := N + c • (1 : Matrix ι ι K)
  let D := shiftedPolynomialDerivative c
  have hStep (w : ι → K) : J (w ᵥ* A) = D (J w) := by
    simp only [A, D, Matrix.vecMul_add, vecMul_smul_matrix, Matrix.vecMul_one, map_add, map_smul,
      hJ, shiftedPolynomialDerivative_apply]
  have hPow (n : ℕ) : J (v ᵥ* A ^ n) = (D ^ n) (J v) := by
    induction n with
    | zero => simp [Matrix.vecMul_one]
    | succ n ih =>
      rw [pow_succ A, ← Matrix.vecMul_vecMul, hStep, ih, pow_succ' D, Module.End.mul_apply]
  change J (v ᵥ* aeval A P) = (aeval D P) (J v)
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, Matrix.vecMul_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      vecMul_smul_matrix, map_smul, LinearMap.smul_apply, hPow]

/-- The transformed logarithmic coefficients are the signed rising
Pochhammer action on the actual source coefficients. -/
theorem fourierLogBlockEquiv_coeff_succ (a : K) (ha : ∀ n : ℤ, a ≠ (n : K))
    (s : K[X]⸨X⸩) (n : ℕ) :
    (fourierLogBlockEquiv a ha s).coeff ((n : ℤ) + 1) = (-1 : K) ^ n •
      shiftedPolynomialDifferentialOperator (a + 1) (ascPochhammer K n) (s.coeff (n : ℤ)) := by
  have h := generalizedLogLaplaceSeries_rising_source_mode a
    (logMixing_noninteger_forward_nonzero a ha) (fourierLogBlockEquiv a ha s) n
  rw [fourierLogBlockEquiv_laplace] at h
  rw [h, smul_smul, ← mul_pow]
  simp

/-- In a logarithmic row representation the same coefficient is computed by
right multiplication with the Pochhammer polynomial of the nilpotent part. -/
theorem fourierLogBlockEquiv_coeff_of_logRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : K) (ha : ∀ n : ℤ, a ≠ (n : K)) (J : (ι → K) →ₗ[K] K[X]) (N : Matrix ι ι K)
    (hJ : ∀ v, J (v ᵥ* N) = (J v).derivative) (s : K[X]⸨X⸩) (n : ℕ) (v : ι → K)
    (hRow : s.coeff (n : ℤ) = J v) :
    (fourierLogBlockEquiv a ha s).coeff ((n : ℤ) + 1) = (-1 : K) ^ n •
      J (v ᵥ* aeval (N + (a + 1) • 1) (ascPochhammer K n)) := by
  rw [fourierLogBlockEquiv_coeff_succ, hRow, rowLog_aeval J N hJ]

/-- An exact logarithmic Fourier realization yields the matrix coefficient formula on
the entire direct sum. The sign and index shift record the source convention of
`generalizedLogLaplaceSeries`. -/
theorem matrixFourierCoefficient_of_logRowRealization
    {ι b : Type*} [Fintype ι] [DecidableEq ι] [Fintype b] [DecidableEq b] {s : b → ℕ}
    (e : ι ≃ Σ c, Fin (s c)) (a : b → ℚ) (ha : ∀ c, ∀ n : ℕ, (a c : K) + (n + 1 : ℕ) ≠ 0)
    (N : ∀ c, Matrix (Fin (s c)) (Fin (s c)) K)
    (J : ∀ c, (Fin (s c) → K) →ₗ[K] K[X]) (hInjective : ∀ c, Function.Injective (J c))
    (hDerivative : ∀ c v, J c (v ᵥ* N c) = (J c v).derivative)
    (Y V : Matrix ι ι K⸨X⸩) (u : ι → b → K[X]⸨X⸩)
    (hSource : ∀ i c (n : ℕ), (-1 : K) ^ n • (u i c).coeff ((n : ℤ) + 1) =
      J c (fun j => (V i (e.symm ⟨c, j⟩)).coeff (n : ℤ)))
    (hLaplace : ∀ i c (n : ℕ), (generalizedLogLaplaceSeries (a c : K) (ha c) (u i c)).coeff (n : ℤ) =
      J c (fun j => (Y i (e.symm ⟨c, j⟩)).coeff (n : ℤ))) (n : ℕ) :
    V.map (fun f => f.coeff (n : ℤ)) = Y.map (fun f => f.coeff (n : ℤ)) *
      aeval (fourierBlockExponent e a N + 1) (ascPochhammer K n) := by
  apply Matrix.ext
  intro i j
  obtain ⟨c, k, rfl⟩ : ∃ c, ∃ k : Fin (s c), e.symm ⟨c, k⟩ = j :=
    ⟨(e j).1, (e j).2, e.symm_apply_apply j⟩
  have he := generalizedLogLaplaceSeries_rising_source_mode (a c : K) (ha c) (u i c) n
  rw [hSource i c n, hLaplace i c n, ← rowLog_aeval (J c) (N c) (hDerivative c)] at he
  have hRow := congrFun (hInjective c he) k
  change (V i (e.symm ⟨c,k⟩)).coeff (n : ℤ) = _
  rw [mul_aeval_fourierBlockExponent_apply]
  exact hRow.symm

end EValuesFactorization
