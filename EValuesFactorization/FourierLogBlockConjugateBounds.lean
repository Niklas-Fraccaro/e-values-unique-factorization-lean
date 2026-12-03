import EValuesFactorization.FourierFrameCoefficientDenominators
import EValuesFactorization.LaurentAffineCoefficientPrefixes
import EValuesFactorization.ArchimedeanRationalSeriesBounds

/-! Uniform conjugate bounds for the original Fourier blocks of the normalized frame. -/

noncomputable section

open HahnSeries StrictEUnit Finset
open scoped LaurentSeries Matrix PowerSeries NNReal

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Finite (K →+* ℂ)]

local notation "PS" => PowerSeries K
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K

/-- Every conjugate of the extracted block has exponential coefficient
growth if the normalized power-series frame does. -/
theorem exists_archimedean_fourierFrameBlock_coeff_bound
    (r : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (mode : ℕ → Matrix ι ι K) (j : ι) (d : ℕ) (hMode : ∀ t, d ≤ t → mode t = 0)
    (q : ℕ) (m : ℤ) (u : LaurentSeries (Polynomial K))
    (hCoeff : let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
      ∀ (k t : ℕ), ((u.coeff (k : ℤ)).coeff t) =
        (∑ i, ordinaryLaurentExpansion (r i) * (V * (mode t).map (algebraMap K S)) i j).coeff
          ((q : ℤ) * (k : ℤ) + m))
    (B : ℝ) (hB : 1 ≤ B)
    (hZ : ∀ (σ : K →+* ℂ) n i j, ‖σ (PowerSeries.coeff K n (Z i j))‖ ≤ B ^ (n + 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : K →+* ℂ) (k t : ℕ),
      ‖σ ((u.coeff (k : ℤ)).coeff t)‖ ≤ C ^ (k + 1) := by
  classical
  let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
  let y (t : ℕ) : S := ∑ i, ordinaryLaurentExpansion (r i) * (V * (mode t).map (algebraMap K S)) i j
  have hEach (t : Fin d) : ∃ l : ℕ, ∃ G : ℝ, 1 ≤ G ∧ (∀ k < -(l : ℤ), (y t).coeff k = 0) ∧
      ∀ (σ : K →+* ℂ) (n : ℕ), ‖σ ((y t).coeff ((n : ℤ) - l))‖ ≤ G ^ (n + 1) := by
    dsimp only [y, V]
    rw [fourierFrameRow_eq_sum_rationalLaurentProducts r L Z (mode t) j]
    exact exists_archimedean_sum_rationalLaurentProducts_coeff_bound
      (fun a : ι × (ι × ι) =>
        r a.1 * rationalEvalFiniteLaurent (L a.1 a.2.2) * algebraMap K F (mode t a.2.1 j))
      (fun a => Z a.2.2 a.2.1) B hB (fun σ n a => hZ σ n a.2.2 a.2.1)
  choose l G hG hLower hBound using hEach
  choose a _ hIndex using fun t : Fin d =>
    exists_affine_coeff_index_of_laurentPrefix (y t) (l t) (hLower t) q m
  let H (t : Fin d) : ℝ≥0 := ⟨(G t) ^ (a t + 1), pow_nonneg (zero_le_one.trans (hG t)) _⟩
  let C : ℝ≥0 := max 1 (univ.sup H)
  have hC : 1 ≤ (C : ℝ) := (le_max_left _ _ : 1 ≤ C)
  have hH (t : Fin d) : (G t) ^ (a t + 1) ≤ (C : ℝ) :=
    ((le_sup (f := H) (mem_univ t)).trans (le_max_right _ _) : H t ≤ C)
  refine ⟨C, hC, fun σ k t => ?_⟩
  have hExtract : (u.coeff (k : ℤ)).coeff t = (y t).coeff ((q : ℤ) * (k : ℤ) + m) := hCoeff k t
  rw [hExtract]
  by_cases ht : t < d
  · let i : Fin d := ⟨t, ht⟩
    rcases hIndex i k (a i * (k + 1)) k le_rfl le_rfl with hZero | ⟨n, hn, hShift⟩
    · rw [hZero, map_zero, norm_zero]
      positivity
    · change ‖σ ((y i).coeff ((q : ℤ) * (k : ℤ) + m))‖ ≤ (C : ℝ) ^ (k + 1)
      rw [hShift]
      apply (hBound i σ n).trans
      calc
        _ ≤ (G i) ^ ((a i + 1) * (k + 1)) := pow_le_pow_right₀ (hG i) (by
          rw [Nat.add_mul, one_mul]
          omega)
        _ = ((G i) ^ (a i + 1)) ^ (k + 1) := pow_mul _ _ _
        _ ≤ (C : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (hG i)) _) (hH i) _
  · have hy : y t = 0 := by simp [y, hMode t (by omega)]
    rw [hy, HahnSeries.coeff_zero, map_zero, norm_zero]
    positivity

end EValuesFactorization
