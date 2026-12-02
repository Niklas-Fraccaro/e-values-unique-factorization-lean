import EValuesFactorization.ArchimedeanEulerCoefficientBounds
import Mathlib.Analysis.Complex.Basic

/-! Uniform archimedean bounds over the embeddings of a coefficient field. -/

noncomputable section

open Finset StrictEUnit
open scoped PowerSeries NNReal

namespace EValuesFactorization

section CoefficientMap

variable {K L : Type*} [Field K] [Field L] (σ : K →+* L)

private theorem map_powerSeriesEuler (f : K⟦X⟧) :
    PowerSeries.map σ (powerSeriesEuler f) = powerSeriesEuler (PowerSeries.map σ f) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, coeff_powerSeriesEuler, map_mul, map_natCast]

private theorem map_polynomial_toPowerSeries (T : Polynomial K) :
    PowerSeries.map σ (T : K⟦X⟧) = (T.map σ : L⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]

variable {J : Type*} [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1300000 in
/-- Mapping coefficients along a field homomorphism preserves the cleared
Euler equation and its normalized initial coefficient. -/
theorem clearedEulerReduction_map_coefficients
    (T : Polynomial K) (U : Matrix J J (Polynomial K))
    (Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) :
    let Y' := (PowerSeries.map σ).mapMatrix Y
    let U' := (Polynomial.mapRingHom σ).mapMatrix U
    let M' := σ.mapMatrix M
    (PowerSeries.constantCoeff L).mapMatrix Y' = 1 ∧
      (T.map σ : L⟦X⟧) • (Y'.map powerSeriesEuler + Y' * (PowerSeries.C L).mapMatrix M') =
        Polynomial.coeToPowerSeries.ringHom.mapMatrix U' * Y' := by
  let F : Matrix J J K⟦X⟧ →+* Matrix J J L⟦X⟧ := (PowerSeries.map σ).mapMatrix
  let U' := (Polynomial.mapRingHom σ).mapMatrix U
  have hC₀ : (PowerSeries.constantCoeff L).mapMatrix (F Y) =
      σ.mapMatrix ((PowerSeries.constantCoeff K).mapMatrix Y) := by
    ext i j : 1
    change PowerSeries.constantCoeff L (PowerSeries.map σ (Y i j)) =
      σ (PowerSeries.constantCoeff K (Y i j))
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  have hEuler : F (Y.map powerSeriesEuler) = (F Y).map powerSeriesEuler :=
    Matrix.ext fun i j => map_powerSeriesEuler σ (Y i j)
  have hConst : F ((PowerSeries.C K).mapMatrix M) = (PowerSeries.C L).mapMatrix (σ.mapMatrix M) :=
    Matrix.ext fun i j => PowerSeries.map_C σ (M i j)
  have hU : F (Polynomial.coeToPowerSeries.ringHom.mapMatrix U) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U' :=
    Matrix.ext fun i j => map_polynomial_toPowerSeries σ (U i j)
  have hSmul (W : Matrix J J K⟦X⟧) :
      F ((T : K⟦X⟧) • W) = (T.map σ : L⟦X⟧) • F W := by
    ext i j : 1
    change PowerSeries.map σ ((T : K⟦X⟧) * W i j) =
      (T.map σ : L⟦X⟧) * PowerSeries.map σ (W i j)
    rw [map_mul, map_polynomial_toPowerSeries]
  refine ⟨?_, ?_⟩
  · change (PowerSeries.constantCoeff L).mapMatrix (F Y) = 1
    rw [hC₀, hY₀, map_one]
  · have h := congrArg F hEq
    rw [hSmul, map_add, map_mul, map_mul, hEuler, hConst, hU] at h
    exact h

end CoefficientMap

section Conjugates

variable {K J : Type*} [Field K] [Finite (K →+* ℂ)] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1300000 in
/-- A single exponential bound applies to all matrix entries and all complex
embeddings of a normalized cleared Euler reduction over a number field. -/
theorem exists_uniform_archimedean_clearedEulerReduction_coeff_bound
    (T : Polynomial K) (U : Matrix J J (Polynomial K)) (hT : T.coeff 0 ≠ 0)
    (Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (σ : K →+* ℂ) n i j,
      ‖σ (PowerSeries.coeff K n (Y i j))‖ ≤ B ^ (n + 1) := by
  classical
  letI : Fintype (K →+* ℂ) := Fintype.ofFinite _
  have hEach (σ : K →+* ℂ) : ∃ A L : ℝ≥0, 0 < A ∧ 1 ≤ L ∧ ∀ n i j,
      ‖σ (PowerSeries.coeff K n (Y i j))‖₊ ≤ A * L ^ n := by
    obtain ⟨hY₀', hEq'⟩ := clearedEulerReduction_map_coefficients σ T U Y M hY₀ hEq
    have hT' : (T.map σ).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_map]
      intro hz
      rw [← map_zero σ] at hz
      exact hT (σ.injective hz)
    obtain ⟨A, L, hA, hL, hBound⟩ := exists_archimedean_clearedEulerReduction_coeff_bound
      Complex.norm_natCast (T.map σ) ((Polynomial.mapRingHom σ).mapMatrix U) hT'
      ((PowerSeries.map σ).mapMatrix Y) (σ.mapMatrix M) hY₀' hEq'
    exact ⟨A, L, hA, hL, by
      simpa only [RingHom.mapMatrix_apply, PowerSeries.coeff_map] using hBound⟩
  choose A L _ _ hBound using hEach
  let B : ℝ≥0 := max 1 ((univ : Finset (K →+* ℂ)).sup fun σ => max (A σ) (L σ))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, by exact_mod_cast hB, ?_⟩
  intro σ n i j
  have hMax : max (A σ) (L σ) ≤ B :=
    (le_sup (f := fun σ => max (A σ) (L σ)) (mem_univ σ)).trans (le_max_right _ _)
  have hLe : ‖σ (PowerSeries.coeff K n (Y i j))‖₊ ≤ B ^ (n + 1) := by
    rw [pow_succ']
    exact (hBound σ n i j).trans (mul_le_mul' ((le_max_left _ _).trans hMax)
      (pow_le_pow_left' ((le_max_right _ _).trans hMax) _))
  exact_mod_cast hLe

end Conjugates

end EValuesFactorization
