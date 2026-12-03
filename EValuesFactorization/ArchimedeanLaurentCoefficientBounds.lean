import EValuesFactorization.ArchimedeanEulerConjugateBounds
import EValuesFactorization.ClearedLaurentEulerNormalization

/-! Uniform archimedean bounds are stable under finite Laurent prefactors. -/

noncomputable section

open Finset HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries NNReal

namespace EValuesFactorization

variable {K J : Type*} [Field K] [Finite (K →+* ℂ)] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1900000 in
/-- Multiplication by a polynomial matrix preserves uniform exponential
coefficient growth across all embeddings. -/
theorem exists_uniform_archimedean_polynomialMatrix_mul_coeff_bound
    (Q : Matrix J J K[X]) (Y : Matrix J J K⟦X⟧) {B : ℝ} (hB : 1 ≤ B)
    (hY : ∀ (σ : K →+* ℂ) n i j, ‖σ (PowerSeries.coeff K n (Y i j))‖ ≤ B ^ (n + 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : K →+* ℂ) n i j,
      ‖σ (PowerSeries.coeff K n ((Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * Y) i j))‖ ≤
        C ^ (n + 1) := by
  classical
  letI : Fintype (K →+* ℂ) := Fintype.ofFinite _
  let R : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  have hR : 1 ≤ R := hB
  let bound (x : (K →+* ℂ) × J × J) : ℝ≥0 :=
    (Q x.2.1 x.2.2).support.sup fun n => ‖x.1 ((Q x.2.1 x.2.2).coeff n)‖₊
  let A : ℝ≥0 := univ.sup bound
  have hA (x : (K →+* ℂ) × J × J) : bound x ≤ A :=
    le_sup (f := bound) (mem_univ x)
  have hQ (σ : K →+* ℂ) (n : ℕ) (i j : J) : ‖σ ((Q i j).coeff n)‖₊ ≤ A := by
    by_cases hn : n ∈ (Q i j).support
    · have hLocal : ‖σ ((Q i j).coeff n)‖₊ ≤ bound (σ, i, j) :=
        le_sup (f := fun m => ‖σ ((Q i j).coeff m)‖₊) hn
      exact hLocal.trans (hA (σ, i, j))
    · simp [Polynomial.not_mem_support_iff.mp hn]
  let D : ℝ≥0 := max 1 ((Fintype.card J : ℝ≥0) * A)
  have hD : 1 ≤ D := le_max_left _ _
  let C := (2 : ℝ≥0) * R * D
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hR) hD
  refine ⟨C, by exact_mod_cast hC, fun σ n i j => ?_⟩
  suffices h : ‖σ (PowerSeries.coeff K n ((Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * Y) i j))‖₊
      ≤ C ^ (n + 1) by
    change ‖σ _‖ ≤ (C : ℝ) ^ (n + 1)
    exact_mod_cast h
  rw [Matrix.mul_apply, map_sum, map_sum]
  apply (nnnorm_sum_le _ _).trans
  have hEntry (k : J) :
      ‖σ (PowerSeries.coeff K n ((Q i k : K⟦X⟧) * Y k j))‖₊ ≤
        ((n + 1 : ℕ) : ℝ≥0) * (A * R ^ (n + 1)) := by
    rw [PowerSeries.coeff_mul, map_sum]
    apply (nnnorm_sum_le _ _).trans
    calc
      _ ≤ ∑ _u ∈ antidiagonal n, A * R ^ (n + 1) := by
        apply sum_le_sum
        intro u hu
        have hu₂ : u.2 ≤ n := by have := mem_antidiagonal.mp hu; omega
        rw [map_mul, nnnorm_mul, Polynomial.coeff_coe]
        apply mul_le_mul' (hQ σ _ _ _)
        have hSmall : ‖σ (PowerSeries.coeff K u.2 (Y k j))‖₊ ≤ R ^ (u.2 + 1) := by
          exact_mod_cast hY σ u.2 k j
        exact hSmall.trans (pow_le_pow_right₀ hR (Nat.succ_le_succ hu₂))
      _ = _ := by rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
  have hTwo : ((n + 1 : ℕ) : ℝ≥0) ≤ 2 ^ (n + 1) := by
    have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
  calc
    _ ≤ ∑ _k : J, ((n + 1 : ℕ) : ℝ≥0) * (A * R ^ (n + 1)) :=
      sum_le_sum fun k _ => hEntry k
    _ = ((Fintype.card J : ℝ≥0) * A) * (((n + 1 : ℕ) : ℝ≥0) * R ^ (n + 1)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ D ^ (n + 1) * (2 ^ (n + 1) * R ^ (n + 1)) := by
      apply mul_le_mul'
      · exact (le_max_right _ _).trans (by simpa only [pow_one] using
          (pow_le_pow_right₀ hD (Nat.succ_pos n) : D ^ 1 ≤ D ^ (n + 1)))
      · exact mul_le_mul_right' hTwo _
    _ = _ := by simp only [C, mul_pow]; ring

set_option maxHeartbeats 1500000 in
/-- A finite Laurent prefactor shifts the lower bound on the indices by
a fixed amount and preserves uniform exponential growth. -/
theorem exists_uniform_archimedean_finiteLaurentMatrix_mul_coeff_bound
    {F : Type*} [Field F] [Finite (F →+* ℂ)]
    (P : Matrix J J (LaurentPolynomial F)) (Y : Matrix J J F⟦X⟧) {B : ℝ} (hB : 1 ≤ B)
    (hY : ∀ (σ : F →+* ℂ) n i j, ‖σ (PowerSeries.coeff F n (Y i j))‖ ≤ B ^ (n + 1)) :
    let W := laurentPolynomialToSeries.toRingHom.mapMatrix P * (ofPowerSeries ℤ F).mapMatrix Y
    ∃ a : ℤ, ∃ C : ℝ, 1 ≤ C ∧
      (∀ i j k, k < a → (W i j).coeff k = 0) ∧
      ∀ (σ : F →+* ℂ) (n : ℕ) i j, ‖σ ((W i j).coeff (a + (n : ℤ)))‖ ≤ C ^ (n + 1) := by
  let τ := Polynomial.coeToPowerSeries.ringHom (R := F)
  let Φ := (ofPowerSeries ℤ F).mapMatrix (m := J)
  let Ψ := (laurentPolynomialToSeries (k := F)).toRingHom.mapMatrix (m := J)
  let W := Ψ P * Φ Y
  obtain ⟨m, Q, hQ⟩ := exists_polynomialMatrix_of_laurent_shift P
  let V := τ.mapMatrix Q * Y
  have hW : single (m : ℤ) (1 : F) • W = Φ V := by
    change single (m : ℤ) (1 : F) • (Ψ P * Φ Y) = Φ (τ.mapMatrix Q * Y)
    rw [← Matrix.smul_mul, map_mul]
    have hQ' : Φ (τ.mapMatrix Q) = single (m : ℤ) (1 : F) • Ψ P := hQ
    rw [hQ']
  have hShift (i j : J) (k : ℤ) :
      (ofPowerSeries ℤ F (V i j)).coeff (k + (m : ℤ)) = (W i j).coeff k := by
    have h := congrArg (fun A : Matrix J J F⸨X⸩ => (A i j).coeff (k + (m : ℤ))) hW
    change (single (m : ℤ) (1 : F) * W i j).coeff (k + (m : ℤ)) = _ at h
    rw [HahnSeries.coeff_single_mul_add, one_mul] at h
    exact h.symm
  obtain ⟨C, hC, hBound⟩ := exists_uniform_archimedean_polynomialMatrix_mul_coeff_bound Q Y hB hY
  refine ⟨-(m : ℤ), C, hC, ?_, ?_⟩
  · intro i j k hk
    change (W i j).coeff k = 0
    rw [← hShift, ofPowerSeries_apply, embDomain_notin_image_support]
    rintro ⟨l, _, hl⟩
    change (l : ℤ) = k + (m : ℤ) at hl
    omega
  · intro σ n i j
    change ‖σ ((W i j).coeff (-(m : ℤ) + (n : ℤ)))‖ ≤ _
    rw [← hShift, show -(m : ℤ) + (n : ℤ) + (m : ℤ) = (n : ℤ) by omega,
      ofPowerSeries_apply_coeff]
    exact hBound σ n i j

/-- A normalized cleared Euler gauge supplies exponential conjugate bounds
for its original Laurent frame, including a common lower Laurent index. -/
theorem exists_uniform_archimedean_laurentEulerFrame_coeff_bound
    (T : K[X]) (hT : T.coeff 0 ≠ 0) (U : Matrix J J K[X]) (M : Matrix J J K)
    (P : Matrix J J (LaurentPolynomial K)) (Z : Matrix J J K⟦X⟧)
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1)
    (hEq : (T : K⟦X⟧) • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z) :
    let V := laurentPolynomialToSeries.toRingHom.mapMatrix P * (ofPowerSeries ℤ K).mapMatrix Z
    ∃ a : ℤ, ∃ C : ℝ, 1 ≤ C ∧
      (∀ i j k, k < a → (V i j).coeff k = 0) ∧
      ∀ (σ : K →+* ℂ) (n : ℕ) i j, ‖σ ((V i j).coeff (a + (n : ℤ)))‖ ≤ C ^ (n + 1) := by
  obtain ⟨B, hB, hBound⟩ :=
    exists_uniform_archimedean_clearedEulerReduction_coeff_bound T U hT Z M hZ₀ hEq
  exact exists_uniform_archimedean_finiteLaurentMatrix_mul_coeff_bound P Z hB hBound

end EValuesFactorization
