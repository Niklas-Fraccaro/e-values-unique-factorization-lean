import EValuesFactorization.RationalLaurentExpansionDenominators
import EValuesFactorization.PowerSeriesPrefixMultiplication

/-! Fixed rational basis coefficients preserve prefix bounds on Laurent products. -/

noncomputable section

open HahnSeries StrictEUnit Finset
open scoped LaurentSeries PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

local notation "PS" => PowerSeries K
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K

private theorem exists_denominator_of_rationalLaurentProduct
    (f : F) (z : PS) :
    ∃ (r C : ℕ), 0 < C ∧
      (∀ k < -(r : ℤ), (ordinaryLaurentExpansion f * ofPowerSeries ℤ K z).coeff k = 0) ∧
      ∀ (n D : ℕ), (∀ m ≤ n, IsIntegral ℤ ((D : K) * PowerSeries.coeff K m z)) →
      ∀ m ≤ n, IsIntegral ℤ
        (((C : K) ^ (n + 1) * (D : K)) *
          (ordinaryLaurentExpansion f * ofPowerSeries ℤ K z).coeff ((m : ℤ) - r)) := by
  obtain ⟨r, P, Q, a, hQ, ha, hExp⟩ := exists_normalizedRationalSeries_of_rationalLaurentExpansion f
  obtain ⟨C, hC, hBound⟩ := exists_denominator_of_normalizedRationalSeries P Q hQ a ha
  have hProd : ordinaryLaurentExpansion f * ofPowerSeries ℤ K z =
      single (-(r : ℤ)) (1 : K) * ofPowerSeries ℤ K (a * z) := by
    rw [hExp, mul_assoc, map_mul]
  refine ⟨r, C, hC, ?_, ?_⟩
  · intro k hk
    rw [hProd, show k = (k + (r : ℤ)) + (-(r : ℤ)) by omega, coeff_single_mul_add, one_mul]
    exact powerSeries_laurent_coeff_neg (a * z) _ (by omega)
  · intro n D hz m hm
    rw [hProd, sub_eq_add_neg, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]
    exact isIntegral_coeff_powerSeries_mul_of_prefix a z ((C : K) ^ (n + 1)) (D : K) n
      (fun j hj => hBound n j hj) hz m hm

/-- In a finite sum of rational multiples of power series, one common
lower Laurent bound and one geometric multiplier suffice for all entries. -/
theorem exists_denominator_of_sum_rationalLaurentProducts
    (f : ι → F) (z : ι → PS) :
    let v : S := ∑ i, ordinaryLaurentExpansion (f i) * ofPowerSeries ℤ K (z i)
    ∃ (r C : ℕ), 0 < C ∧ (∀ k < -(r : ℤ), v.coeff k = 0) ∧
      ∀ n D : ℕ, (∀ m ≤ n, ∀ i, IsIntegral ℤ ((D : K) * PowerSeries.coeff K m (z i))) →
      ∀ m ≤ n, IsIntegral ℤ (((C : K) ^ (n + 1) * (D : K)) * v.coeff ((m : ℤ) - r)) := by
  classical
  choose r C hC hLower hInt using fun i =>
    exists_denominator_of_rationalLaurentProduct (f i) (z i)
  let R := Finset.univ.sup r
  let H := ∏ i, C i
  have hR (i : ι) : r i ≤ R := Finset.le_sup (f := r) (Finset.mem_univ i)
  refine ⟨R, H, Finset.prod_pos fun i _ => hC i, ?_, ?_⟩
  · intro k hk
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i _ => hLower i k (by have := hR i; omega)
  · intro n D hz m hm
    rw [HahnSeries.coeff_sum, mul_sum]
    apply IsIntegral.sum
    intro i _
    let j := (m : ℤ) - R
    by_cases hj : j < -(r i : ℤ)
    · rw [hLower i j hj, mul_zero]
      exact isIntegral_zero
    · let k := (j + (r i : ℤ)).toNat
      have hk : (k : ℤ) = j + (r i : ℤ) := Int.toNat_of_nonneg (by omega)
      have hDegree : j = (k : ℤ) - r i := by omega
      have hkN : k ≤ n := by have := hR i; dsimp [j] at hk; omega
      have hCoeff := hInt i n D (fun m hm => hz m hm i) k hkN
      have hDiv : C i ∣ H := Finset.dvd_prod_of_mem C (Finset.mem_univ i)
      obtain ⟨e, he⟩ := pow_dvd_pow_of_dvd hDiv (n + 1)
      have hE : IsIntegral ℤ (e : K) := by
        simpa only [map_natCast] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (e : ℤ)))
      have hCast : (H : K) ^ (n + 1) = (C i : K) ^ (n + 1) * (e : K) := by exact_mod_cast he
      change IsIntegral ℤ (((H : K) ^ (n + 1) * (D : K)) *
        (ordinaryLaurentExpansion (f i) * ofPowerSeries ℤ K (z i)).coeff j)
      rw [hDegree, hCast]
      convert hE.mul hCoeff using 1
      ring

end EValuesFactorization
