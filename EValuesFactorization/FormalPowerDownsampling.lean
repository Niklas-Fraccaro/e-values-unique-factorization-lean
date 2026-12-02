import EValuesFactorization.TateLaurentTaylor

/-! Factoring a formally supported power series through the exact Laurent power cover. -/

noncomputable section

open scoped PowerSeries LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- Retain the power-series coefficients in degrees divisible by `m`. -/
def downsamplePowerSeries (m : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk (fun n => PowerSeries.coeff K (m * n) f)

@[simp] theorem coeff_downsamplePowerSeries (m : ℕ) (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff K n (downsamplePowerSeries m f) = PowerSeries.coeff K (m * n) f :=
  PowerSeries.coeff_mk _ _

/-- Vanishing off the degrees divisible by `m` identifies the original
series with the prescribed formal ramification of its downsampling. -/
theorem formalLaurentExpand_downsamplePowerSeries {m : ℕ} (hm : 0 < m) (f : K⟦X⟧)
    (hSupport : ∀ n : ℕ, ¬ m ∣ n → PowerSeries.coeff K n f = 0) :
    TateDisk.formalLaurentExpand K m hm ((downsamplePowerSeries m f : K⟦X⟧) : K⸨X⸩) =
      (f : K⸨X⸩) := by
  apply HahnSeries.ext
  funext i
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  by_cases hi : i ∈ Set.range (fun j : ℤ => (m : ℤ) * j)
  · obtain ⟨j, rfl⟩ := hi
    rw [TateDisk.formalLaurentExpand_coeff_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos (mul_neg_of_pos_of_neg hmZ hj)]
    · rw [if_neg hj, if_neg (not_lt_of_ge (mul_nonneg hmZ.le (le_of_not_gt hj))),
        Int.natAbs_mul, Int.natAbs_natCast, coeff_downsamplePowerSeries]
  · rw [TateDisk.formalLaurentExpand_coeff_notin_range m hm _ hi, PowerSeries.coeff_coe]
    by_cases hn : i < 0
    · rw [if_pos hn]
    · have hNonneg : 0 ≤ i := le_of_not_gt hn
      rw [if_neg hn, hSupport]
      rintro ⟨j, hj⟩
      apply hi
      refine ⟨j, ?_⟩
      rw [← Int.natAbs_of_nonneg hNonneg, hj, Nat.cast_mul]

/-- Contracting a product with a series in the ramified variable contracts only
the other factor. -/
theorem downsamplePowerSeries_mul_of_formalLaurentExpand {m : ℕ} (hm : 0 < m)
    (f g h : K⟦X⟧)
    (he : TateDisk.formalLaurentExpand K m hm (g : K⸨X⸩) = (h : K⸨X⸩)) :
    downsamplePowerSeries m (f * h) = downsamplePowerSeries m f * g := by
  have hmul (n : ℕ) : PowerSeries.coeff K (m * n) h = PowerSeries.coeff K n g := by
    have hcoeff := TateDisk.formalLaurentExpand_coeff_mul m hm (g : K⸨X⸩) (n : ℤ)
    rw [he, ← Nat.cast_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe] at hcoeff
    simpa only [Int.natCast_nonneg, not_false_eq_true, if_false, Int.natAbs_natCast] using hcoeff
  have hzero (n : ℕ) (hn : ¬ m ∣ n) : PowerSeries.coeff K n h = 0 := by
    have hn' : (n : ℤ) ∉ Set.range (fun j : ℤ => (m : ℤ) * j) := by
      rintro ⟨j, hj⟩
      apply hn
      refine ⟨j.natAbs, ?_⟩
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hj.symm
    have hcoeff := TateDisk.formalLaurentExpand_coeff_notin_range m hm (g : K⸨X⸩) hn'
    rw [he, PowerSeries.coeff_coe] at hcoeff
    simpa only [Int.natCast_nonneg, not_false_eq_true, if_false, Int.natAbs_natCast] using hcoeff
  apply PowerSeries.ext
  intro n
  classical
  rw [coeff_downsamplePowerSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    ← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image (fun x => (m * x.1, m * x.2))),
    Finset.sum_image]
  · simp only [hmul, coeff_downsamplePowerSeries]
  · intro x _ y _ hxy
    simpa only [Prod.ext_iff, Nat.mul_left_cancel_iff hm] using hxy
  · simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_antidiagonal]
    rintro _ ⟨x, hx, rfl⟩
    rw [← mul_add, hx]
  · simp only [Finset.mem_image, Finset.mem_antidiagonal]
    rintro ⟨x, y⟩ hxy hmiss
    by_cases hy : m ∣ y
    · obtain ⟨x, rfl⟩ := (Nat.dvd_add_iff_left hy).mpr (hxy ▸ dvd_mul_right m n)
      obtain ⟨y, rfl⟩ := hy
      exact (hmiss ⟨(x, y), Nat.eq_of_mul_eq_mul_left hm (by rw [mul_add]; exact hxy), rfl⟩).elim
    · rw [hzero y hy, mul_zero]

end EValuesFactorization
