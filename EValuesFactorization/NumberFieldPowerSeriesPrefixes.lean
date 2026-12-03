import EValuesFactorization.NormalizedRationalSeriesDenominators
import EValuesFactorization.NumberFieldPowerSeriesEulerDenominators
import WideEIntegralClosed.BroadLaurentConnection

/-! Shift the Laurent coefficient cutoff back to ordinary power-series indices. -/

noncomputable section

open HahnSeries WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "PS" => PowerSeries K
local notation "J" => Bool × ι × ι

def powerSeriesUnitCoeff (Z : (Matrix ι ι PS)ˣ) (m : ℕ) (u : J) : K :=
  PowerSeries.coeff K m ((if u.1 then Z⁻¹ else Z).val u.2.1 u.2.2)

theorem laurentUnitCoeff_powerSeriesEulerLaurentUnit
    (Z : (Matrix ι ι PS)ˣ) (s : ℤ) (m k : ℕ) (h : s + (m : ℤ) = (k : ℤ)) (u : J) :
    laurentUnitCoeff (powerSeriesEulerLaurentUnit Z) s m u = powerSeriesUnitCoeff Z k u := by
  obtain ⟨b, i, j⟩ := u
  unfold laurentUnitCoeff powerSeriesUnitCoeff
  rw [h]
  cases b
  · exact ofPowerSeries_apply_coeff (Z.val i j) k
  · exact ofPowerSeries_apply_coeff ((Z⁻¹).val i j) k

/-- Dropping the fixed Laurent index shift costs a fixed multiplier for
the finitely many missing initial power-series coefficients. -/
theorem exists_powerSeriesUnitPrefixMultiplier_of_shifted
    (Z : (Matrix ι ι PS)ˣ) (s : ℤ) :
    ∃ c : ℕ, 0 < c ∧ ∀ N n D : ℕ, N + s.natAbs ≤ n →
      (∀ m ≤ n, ∀ u, IsIntegral ℤ ((D : K) * laurentUnitCoeff (powerSeriesEulerLaurentUnit Z) s m u)) →
      ∀ m ≤ N, ∀ u, IsIntegral ℤ (((D * c : ℕ) : K) * powerSeriesUnitCoeff Z m u) := by
  classical
  let low : Finset K := ((Finset.range s.toNat).product (Finset.univ : Finset J)).image
    (fun p => powerSeriesUnitCoeff Z p.1 p.2)
  obtain ⟨c, hc, hLow⟩ := exists_positive_integral_multiplier_finset low
  have hNat (a : ℕ) : IsIntegral ℤ (a : K) := by
    simpa only [map_natCast] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (a : ℤ)))
  refine ⟨c, hc, ?_⟩
  intro N n D hN hD m hm u
  rw [Nat.cast_mul]
  by_cases h : s ≤ (m : ℤ)
  · let k := ((m : ℤ) - s).toNat
    have hk : (k : ℤ) = (m : ℤ) - s := Int.toNat_of_nonneg (by omega)
    have hShift : s + (k : ℤ) = (m : ℤ) := by omega
    have hs : -((s.natAbs : ℕ) : ℤ) ≤ s := by cases s <;> simp <;> omega
    have hkLe : k ≤ n := by omega
    have hIntegral := hD k hkLe u
    rw [laurentUnitCoeff_powerSeriesEulerLaurentUnit Z s k m hShift] at hIntegral
    rw [mul_comm (D : K), mul_assoc]
    exact (hNat c).mul hIntegral
  · have hs : 0 ≤ s := by omega
    have hm' : m < s.toNat := by have := Int.toNat_of_nonneg hs; omega
    have hPair : (m, u) ∈ (Finset.range s.toNat).product (Finset.univ : Finset J) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm', Finset.mem_univ u⟩
    have hmem : powerSeriesUnitCoeff Z m u ∈ low :=
      Finset.mem_image_of_mem (fun p : ℕ × J => powerSeriesUnitCoeff Z p.1 p.2) hPair
    rw [mul_assoc]
    exact (hNat _).mul (hLow _ hmem)

/-- The strict and broad bounds of a shifted Laurent frame transfer to
ordinary power-series coefficients of the same normalized frame. -/
theorem powerSeriesPrefixArithmetic_of_shiftedFrameDenominators
    (Z : (Matrix ι ι PS)ˣ) (s : ℤ) :
    let shifted (N D : ℕ) := ∀ m ≤ N, ∀ u, IsIntegral ℤ
      ((D : K) * laurentUnitCoeff (powerSeriesEulerLaurentUnit Z) s m u)
    let ordinary (N D : ℕ) := ∀ m ≤ N, ∀ i j,
      IsIntegral ℤ ((D : K) * PowerSeries.coeff K m (Z.val i j))
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ N, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ shifted N D) →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ N, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ ordinary N D) ∧
    (HasSubfactorialPrefixDenominators shifted → HasSubfactorialPrefixDenominators ordinary) := by
  obtain ⟨c, hc, hTransfer⟩ := exists_powerSeriesUnitPrefixMultiplier_of_shifted Z s
  let a := s.natAbs + 1
  have ha : 0 < a := Nat.succ_pos _
  have hCut (N : ℕ) : N + s.natAbs ≤ a * (N + 1) := by
    dsimp only [a]
    rw [Nat.add_mul, one_mul, Nat.mul_succ]
    omega
  have hC : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  constructor
  · intro h
    obtain ⟨B, hB, hClear⟩ := h
    refine ⟨B ^ (a + 1) * (c : ℝ), one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hC, fun N => ?_⟩
    obtain ⟨D, hD, hSize, hInt⟩ := hClear (a * (N + 1))
    refine ⟨D * c, Nat.mul_pos hD hc, ?_, fun m hm i j => hTransfer N (a * (N + 1)) D (hCut N)
      hInt m hm (false, i, j)⟩
    have hIndex : a * (N + 1) + 1 ≤ (a + 1) * (N + 1) := by
      calc
        _ ≤ a * (N + 1) + (N + 1) := Nat.add_le_add_left (Nat.succ_pos N) _
        _ = _ := by simpa only [one_mul] using (Nat.add_mul a 1 (N + 1)).symm
    rw [Nat.cast_mul, mul_pow, ← pow_mul]
    exact mul_le_mul
      (hSize.trans (pow_le_pow_right₀ hB hIndex))
      (by simpa only [pow_one] using (pow_le_pow_right₀ hC (Nat.succ_pos N) : (c : ℝ) ^ 1 ≤ (c : ℝ) ^ (N + 1)))
      (by positivity) (by positivity)
  · intro h
    apply HasSubfactorialPrefixDenominators.affine_mul h ha (c : ℝ) hC (Q := fun _ E => E = c)
    · intro N
      refine ⟨c, hc, ?_, rfl⟩
      simpa only [pow_one] using (pow_le_pow_right₀ hC (Nat.succ_pos N) : (c : ℝ) ^ 1 ≤ (c : ℝ) ^ (N + 1))
    · intro N D E hInt hE
      subst E
      exact fun m hm i j => hTransfer N (a * (N + 1)) D (hCut N) hInt m hm (false, i, j)

end EValuesFactorization
