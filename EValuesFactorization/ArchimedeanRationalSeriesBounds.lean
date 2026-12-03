import EValuesFactorization.ArchimedeanLaurentCoefficientBounds
import EValuesFactorization.RationalLaurentExpansionDenominators

/-! Fixed rational factors preserve exponential conjugate coefficient growth. -/

noncomputable section

open HahnSeries StrictEUnit Finset
open scoped LaurentSeries Matrix PowerSeries Polynomial NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "PS" => PowerSeries K
local notation "S" => LaurentSeries K

theorem archimedean_powerSeries_mul_coeff_bound (f g : PS) (A B : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hf : ∀ (σ : K →+* ℂ) n, ‖σ (PowerSeries.coeff K n f)‖ ≤ A ^ (n + 1))
    (hg : ∀ (σ : K →+* ℂ) n, ‖σ (PowerSeries.coeff K n g)‖ ≤ B ^ (n + 1)) :
    ∀ (σ : K →+* ℂ) n, ‖σ (PowerSeries.coeff K n (f * g))‖ ≤ (2 * (A * B)) ^ (n + 1) := by
  intro σ n
  rw [PowerSeries.coeff_mul, map_sum, mul_pow, mul_pow]
  apply (norm_sum_le _ _).trans
  have hTerm (k : ℕ × ℕ) (hk : k ∈ antidiagonal n) :
      ‖σ (PowerSeries.coeff K k.1 f * PowerSeries.coeff K k.2 g)‖ ≤ A ^ (n + 1) * B ^ (n + 1) := by
    have hIndex := mem_antidiagonal.mp hk
    rw [map_mul, norm_mul]
    exact mul_le_mul ((hf σ _).trans (pow_le_pow_right₀ hA (by omega)))
      ((hg σ _).trans (pow_le_pow_right₀ hB (by omega))) (norm_nonneg _) (by positivity)
  have hCard : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by
    have hNat : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast hNat.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
  calc
    _ ≤ ∑ _k ∈ antidiagonal n, A ^ (n + 1) * B ^ (n + 1) := sum_le_sum hTerm
    _ = ((n + 1 : ℕ) : ℝ) * (A ^ (n + 1) * B ^ (n + 1)) := by
      rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    _ ≤ 2 ^ (n + 1) * (A ^ (n + 1) * B ^ (n + 1)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring

private theorem archimedean_normalizedRationalSeries_coeff_bound [Finite (K →+* ℂ)]
    (P Q : K[X]) (hQ : Q.coeff 0 = 1) (f : PS) (hf : (Q : PS) * f = P) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (σ : K →+* ℂ) n, ‖σ (PowerSeries.coeff K n f)‖ ≤ B ^ (n + 1) := by
  classical
  letI : Fintype (K →+* ℂ) := Fintype.ofFinite _
  let g := (Q : PS)⁻¹
  have hConst : PowerSeries.constantCoeff K (Q : PS) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, hQ]
    exact one_ne_zero
  have hInv : (Q : PS) * g = 1 := PowerSeries.mul_inv_cancel _ hConst
  have hf' : f = (P : PS) * g := by
    apply mul_left_cancel₀ (show (Q : PS) ≠ 0 from fun e => hConst (by rw [e, map_zero]))
    rw [hf, mul_left_comm, hInv, mul_one]
  have hEach (σ : K →+* ℂ) : ∃ A B : ℝ≥0, 0 < A ∧ 1 ≤ B ∧
      ∀ n : ℕ, ‖σ (PowerSeries.coeff K n g)‖₊ ≤ A * B ^ n := by
    let Q' := Q.map σ
    have hQ' : Q'.coeff 0 ≠ 0 := by
      change (Q.map σ).coeff 0 ≠ 0
      rw [Polynomial.coeff_map, hQ, map_one]
      exact one_ne_zero
    have hConst' : PowerSeries.constantCoeff ℂ (Q' : PowerSeries ℂ) ≠ 0 := by
      rwa [Polynomial.constantCoeff_coe]
    have hMappedInv : PowerSeries.map σ g = (Q' : PowerSeries ℂ)⁻¹ := by
      have h := congrArg (PowerSeries.map σ) hInv
      rw [map_mul, map_one, ← Polynomial.polynomial_map_coe] at h
      apply mul_left_cancel₀ (show (Q' : PowerSeries ℂ) ≠ 0 from fun e => hConst' (by rw [e, map_zero]))
      exact h.trans (PowerSeries.mul_inv_cancel _ hConst').symm
    obtain ⟨A, B, hA, hB, hGrowth⟩ := exists_nnnorm_coeff_polynomial_inv_le Q' hQ'
    refine ⟨A, B, hA, hB, fun n => ?_⟩
    rw [← PowerSeries.coeff_map, hMappedInv]
    exact hGrowth n
  choose A B _ _ hEachBound using hEach
  let C : ℝ≥0 := max 1 (univ.sup (fun σ : K →+* ℂ => max (A σ) (B σ)))
  have hC : 1 ≤ C := le_max_left _ _
  have hg (σ : K →+* ℂ) (n : ℕ) : ‖σ (PowerSeries.coeff K n g)‖ ≤ (C : ℝ) ^ (n + 1) := by
    have hMax : max (A σ) (B σ) ≤ C :=
      (le_sup (f := fun σ : K →+* ℂ => max (A σ) (B σ)) (mem_univ σ)).trans (le_max_right _ _)
    have hLe : ‖σ (PowerSeries.coeff K n g)‖₊ ≤ C ^ (n + 1) := by
      rw [pow_succ']
      exact (hEachBound σ n).trans (mul_le_mul' ((le_max_left _ _).trans hMax)
        (pow_le_pow_left' ((le_max_right _ _).trans hMax) _))
    exact_mod_cast hLe
  let U : Matrix (Fin 1) (Fin 1) K[X] := fun _ _ => P
  let Y : Matrix (Fin 1) (Fin 1) PS := fun _ _ => g
  obtain ⟨R, hR, hBound⟩ := exists_uniform_archimedean_polynomialMatrix_mul_coeff_bound U Y
    (B := (C : ℝ)) (by exact_mod_cast hC) (fun σ n _ _ => hg σ n)
  refine ⟨R, hR, fun σ n => ?_⟩
  have hEntry : (Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) 0 0 = f := by
    rw [hf', Matrix.mul_apply]
    simp [U, Y, Polynomial.coeToPowerSeries.ringHom_apply]
  simpa only [hEntry] using hBound σ n 0 0

/-- A fixed rational Laurent factor adds at most geometric conjugate growth
and a fixed Laurent shift to a power-series coefficient bound. -/
theorem exists_archimedean_rationalLaurentProduct_coeff_bound [Finite (K →+* ℂ)]
    (f : RatFunc K) (z : PS) (B : ℝ) (hB : 1 ≤ B)
    (hz : ∀ (σ : K →+* ℂ) n, ‖σ (PowerSeries.coeff K n z)‖ ≤ B ^ (n + 1)) :
    let y : S := ordinaryLaurentExpansion f * ofPowerSeries ℤ K z
    ∃ (r : ℕ) (C : ℝ), 1 ≤ C ∧ (∀ k < -(r : ℤ), y.coeff k = 0) ∧
      ∀ (σ : K →+* ℂ) (n : ℕ), ‖σ (y.coeff ((n : ℤ) - r))‖ ≤ C ^ (n + 1) := by
  obtain ⟨r, P, Q, a, hQ, ha, hExp⟩ := exists_normalizedRationalSeries_of_rationalLaurentExpansion f
  obtain ⟨A, hA, hArch⟩ := archimedean_normalizedRationalSeries_coeff_bound P Q hQ a ha
  have hC : 1 ≤ 2 * (A * B) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hA hB)
  have hProd : ordinaryLaurentExpansion f * ofPowerSeries ℤ K z =
      single (-(r : ℤ)) (1 : K) * ofPowerSeries ℤ K (a * z) := by
    rw [hExp, mul_assoc, map_mul]
  refine ⟨r, 2 * (A * B), hC, ?_, ?_⟩
  · intro k hk
    rw [hProd, show k = (k + (r : ℤ)) + (-(r : ℤ)) by omega, coeff_single_mul_add, one_mul]
    exact powerSeries_laurent_coeff_neg (a * z) _ (by omega)
  · intro σ n
    rw [hProd, sub_eq_add_neg, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]
    exact archimedean_powerSeries_mul_coeff_bound a z A B hA hB hArch hz σ n

/-- A finite sum of rational multiples has one Laurent lower bound and
one exponential conjugate bound for the complete shifted prefix. -/
theorem exists_archimedean_sum_rationalLaurentProducts_coeff_bound
    {ι : Type*} [Fintype ι] [Finite (K →+* ℂ)]
    (f : ι → RatFunc K) (z : ι → PS) (B : ℝ) (hB : 1 ≤ B)
    (hz : ∀ (σ : K →+* ℂ) n i, ‖σ (PowerSeries.coeff K n (z i))‖ ≤ B ^ (n + 1)) :
    let y : S := ∑ i, ordinaryLaurentExpansion (f i) * ofPowerSeries ℤ K (z i)
    ∃ (r : ℕ) (C : ℝ), 1 ≤ C ∧ (∀ k < -(r : ℤ), y.coeff k = 0) ∧
      ∀ (σ : K →+* ℂ) (n : ℕ), ‖σ (y.coeff ((n : ℤ) - r))‖ ≤ C ^ (n + 1) := by
  classical
  let g (i : ι) := ordinaryLaurentExpansion (f i) * ofPowerSeries ℤ K (z i)
  let y : S := ∑ i, g i
  choose r C hC hLower hBound using fun i =>
    exists_archimedean_rationalLaurentProduct_coeff_bound (f i) (z i) B hB (fun σ n => hz σ n i)
  let R := univ.sup r
  let P (i : ι) : ℝ≥0 := ⟨C i, zero_le_one.trans (hC i)⟩
  let D : ℝ≥0 := max 1 (univ.sup P)
  let M : ℝ := max 1 (Fintype.card ι : ℝ)
  have hD : 1 ≤ D := le_max_left _ _
  have hD₁ : 1 ≤ (D : ℝ) := hD
  have hM : 1 ≤ M := le_max_left _ _
  have hR (i : ι) : r i ≤ R := le_sup (f := r) (mem_univ i)
  have hCD (i : ι) : C i ≤ (D : ℝ) := ((le_sup (f := P) (mem_univ i)).trans (le_max_right _ _) :
    P i ≤ D)
  refine ⟨R, M * (D : ℝ), one_le_mul_of_one_le_of_one_le hM hD₁, ?_, ?_⟩
  · intro k hk
    change (∑ i, g i).coeff k = 0
    rw [HahnSeries.coeff_sum]
    exact sum_eq_zero fun i _ => hLower i k (by have := hR i; omega)
  · intro σ n
    let j := (n : ℤ) - R
    have hTerm (i : ι) : ‖σ ((g i).coeff j)‖ ≤ (D : ℝ) ^ (n + 1) := by
      by_cases hj : j < -(r i : ℤ)
      · rw [hLower i j hj, map_zero, norm_zero]
        positivity
      · let k := (j + (r i : ℤ)).toNat
        have hk : (k : ℤ) = j + (r i : ℤ) := Int.toNat_of_nonneg (by omega)
        have hDegree : j = (k : ℤ) - r i := by omega
        have hkN : k ≤ n := by have := hR i; dsimp [j] at hk; omega
        rw [hDegree]
        exact (hBound i σ k).trans
          ((pow_le_pow_left₀ (zero_le_one.trans (hC i)) (hCD i) _).trans
            (pow_le_pow_right₀ hD₁ (by omega)))
    change ‖σ ((∑ i, g i).coeff j)‖ ≤ _
    rw [HahnSeries.coeff_sum, map_sum, mul_pow]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : ι, (D : ℝ) ^ (n + 1) := sum_le_sum fun i _ => hTerm i
      _ = (Fintype.card ι : ℝ) * (D : ℝ) ^ (n + 1) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ M ^ (n + 1) * (D : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by
          simpa only [pow_one] using (pow_le_pow_right₀ hM (Nat.succ_pos n) : M ^ 1 ≤ M ^ (n + 1))))
          (by positivity)

end EValuesFactorization
