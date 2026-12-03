import EValuesFactorization.FourierFrameCoefficientDenominators
import EValuesFactorization.LaurentAffineCoefficientPrefixes
import EValuesFactorization.LaplaceCoefficientArithmetic
import WideEIntegralClosed.BroadLaurentConnection

/-! A common normalized-frame prefix clears all modes of an extracted Fourier block. -/

noncomputable section

open HahnSeries StrictEUnit WideEIntegralClosed Finset
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

local notation "PS" => PowerSeries K
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K

/-- The fixed rational basis, Laurent gauge, finite log modes, and residue
sampling cost one geometric multiplier at a common affine cutoff. -/
theorem exists_integral_prefix_transfer_of_fourierFrameBlock
    (r : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (mode : ℕ → Matrix ι ι K) (j : ι) (d : ℕ) (hMode : ∀ t, d ≤ t → mode t = 0)
    (q : ℕ) (m : ℤ) (u : LaurentSeries (Polynomial K))
    (hCoeff : let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
      ∀ (k t : ℕ), ((u.coeff (k : ℤ)).coeff t) =
        (∑ i, ordinaryLaurentExpansion (r i) * (V * (mode t).map (algebraMap K S)) i j).coeff
          ((q : ℤ) * (k : ℤ) + m)) :
    ∃ (a C : ℕ), 0 < a ∧ 0 < C ∧ ∀ N D : ℕ,
      (∀ k ≤ a * (N + 1), ∀ i j, IsIntegral ℤ ((D : K) * PowerSeries.coeff K k (Z i j))) →
      ∀ k ≤ N, ∀ t, IsIntegral ℤ
        (((D * C ^ (a * (N + 1) + 1) : ℕ) : K) * (u.coeff (k : ℤ)).coeff t) := by
  classical
  let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
  let y (t : ℕ) : S := ∑ i, ordinaryLaurentExpansion (r i) * (V * (mode t).map (algebraMap K S)) i j
  choose l G hG hLower hDen using fun t : Fin d =>
    exists_denominator_of_fourierFrameRow r L Z (mode t) j
  choose a₀ ha₀ hCut using fun t : Fin d =>
    exists_affine_integral_prefix_of_laurentPrefix (y t) (l t) (hLower t) q m
  let a := max 1 (univ.sup a₀)
  let C := ∏ t : Fin d, G t
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have haLe (t : Fin d) : a₀ t ≤ a := (le_sup (mem_univ t)).trans (le_max_right _ _)
  refine ⟨a, C, ha, prod_pos (fun t _ => hG t), ?_⟩
  intro N D hZ k hk t
  have hExtract : (u.coeff (k : ℤ)).coeff t = (y t).coeff ((q : ℤ) * (k : ℤ) + m) := hCoeff k t
  rw [hExtract]
  by_cases ht : t < d
  · let i : Fin d := ⟨t, ht⟩
    let b := a * (N + 1)
    have hCutLe : a₀ i * (N + 1) ≤ b := Nat.mul_le_mul_right _ (haLe i)
    have hRow := hCut i N b k hCutLe hk ((G i : K) ^ (b + 1) * (D : K)) (hDen i b D hZ)
    have hGdvd : G i ∣ C := dvd_prod_of_mem G (mem_univ i)
    obtain ⟨E, hE⟩ := pow_dvd_pow_of_dvd hGdvd (b + 1)
    have hEInt : IsIntegral ℤ (E : K) := by
      simpa only [map_natCast] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (E : ℤ)))
    have hCast : (C : K) ^ (b + 1) = (G i : K) ^ (b + 1) * (E : K) := by exact_mod_cast hE
    change IsIntegral ℤ (((D * C ^ (b + 1) : ℕ) : K) * (y i).coeff ((q : ℤ) * (k : ℤ) + m))
    rw [Nat.cast_mul, Nat.cast_pow, hCast]
    convert hEInt.mul hRow using 1
    ring
  · have hy : y t = 0 := by
      simp [y, hMode t (by omega)]
    rw [hy, HahnSeries.coeff_zero, mul_zero]
    exact isIntegral_zero

/-- The full extracted Fourier block inherits either strict or broad
prefix arithmetic from the normalized power-series frame. -/
theorem fourierFrameBlock_prefixArithmetic
    (r : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (mode : ℕ → Matrix ι ι K) (j : ι) (d : ℕ) (hMode : ∀ t, d ≤ t → mode t = 0)
    (q : ℕ) (m : ℤ) (u : LaurentSeries (Polynomial K))
    (hCoeff : let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
      ∀ (k t : ℕ), ((u.coeff (k : ℤ)).coeff t) =
        (∑ i, ordinaryLaurentExpansion (r i) * (V * (mode t).map (algebraMap K S)) i j).coeff
          ((q : ℤ) * (k : ℤ) + m)) :
    let input (N D : ℕ) := ∀ k ≤ N, ∀ i j, IsIntegral ℤ ((D : K) * PowerSeries.coeff K k (Z i j))
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ N, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ input N D) →
      LogSeriesPrefixArithmetic u) ∧
    (HasSubfactorialPrefixDenominators input →
      HasSubfactorialPrefixDenominators fun N D =>
        ∀ k ≤ N, ∀ t, IsIntegral ℤ ((D : K) * (u.coeff (k : ℤ)).coeff t)) := by
  obtain ⟨a, C, ha, hC, hTransfer⟩ :=
    exists_integral_prefix_transfer_of_fourierFrameBlock r L Z mode j d hMode q m u hCoeff
  have hC₁ : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  have hPow (B : ℝ) (hB : 1 ≤ B) (N : ℕ) :
      B ^ (a * (N + 1) + 1) ≤ (B ^ (a + 1)) ^ (N + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hB (by rw [Nat.add_mul, one_mul]; omega)
  constructor
  · intro h
    obtain ⟨B, hB, hClear⟩ := h
    have hBC : 1 ≤ B * (C : ℝ) := one_le_mul_of_one_le_of_one_le hB hC₁
    refine ⟨(B * (C : ℝ)) ^ (a + 1), one_le_pow₀ hBC, fun N => ?_⟩
    obtain ⟨D, hD, hSize, hInput⟩ := hClear (a * (N + 1))
    refine ⟨D * C ^ (a * (N + 1) + 1), Nat.mul_pos hD (pow_pos hC _), ?_, hTransfer N D hInput⟩
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hSize (by positivity)).trans (by rw [← mul_pow]; exact hPow _ hBC N)
  · intro h
    apply HasSubfactorialPrefixDenominators.affine_mul h ha ((C : ℝ) ^ (a + 1)) (one_le_pow₀ hC₁)
      (Q := fun N E => E = C ^ (a * (N + 1) + 1))
    · intro N
      refine ⟨C ^ (a * (N + 1) + 1), pow_pos hC _, ?_, rfl⟩
      simpa only [Nat.cast_pow] using hPow (C : ℝ) hC₁ N
    · intro N D E hInput hE
      subst E
      exact hTransfer N D hInput

end EValuesFactorization
