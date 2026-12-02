import EValuesFactorization.EulerCommutatorSpectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Padics.RingHoms

/-! Uniform ordinary-radius bounds for bounded Tate Euler coefficient matrices. -/

noncomputable section

open Finset Polynomial StrictEUnit IsUltrametricDist
open scoped PowerSeries NNReal ENNReal

namespace EValuesFactorization

variable {K J : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype J] [DecidableEq J] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CharZero K]

private theorem not_dvd_den_of_padic_rat_norm_le_one (r : ℚ) (hr : ‖(r : ℚ_[p])‖ ≤ 1) :
    ¬ p ∣ r.den := by
  intro h
  have hUnit := PadicInt.isUnit_den r hr
  have hOne := PadicInt.isUnit_iff.mp hUnit
  have hLt := (PadicInt.norm_lt_one_iff_dvd (r.den : ℤ_[p])).mpr
    ((Nat.castRingHom ℤ_[p]).map_dvd h)
  exact (not_lt_of_ge hOne.ge) hLt

set_option maxHeartbeats 1300000 in
/-- The ordinary radius of the normalized reduction is bounded below uniformly
in the residue exponents, in terms of the prime, matrix size, and coefficient norm. -/
theorem factorial_pow_div_le_matrixPowerSeriesRadius_of_bounded_rational_eulerReduction
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (B : ℝ≥0) (hB : 1 ≤ B) (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ B)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ r : ℚ, (r : K) = a)
    (hInt : ∀ a ∈ M.charpoly.roots, ‖a‖ ≤ 1) :
    (padicFactorialRadius p : ℝ≥0∞) ^ (Fintype.card J * Fintype.card J) /
      (B : ℝ≥0∞) ^ (Fintype.card J * Fintype.card J) ≤
      matrixPowerSeriesRadius Y := by
  classical
  let T := eulerCommutatorMatrix M
  obtain ⟨hSplitT, hProv⟩ := eulerCommutatorMatrix_splits_and_root_differences M hSplit
  let roots := T.charpoly.roots.toList
  have hRoot (k : Fin roots.length) :
      ∃ r : ℚ, (r : K) = roots.get k ∧ ¬ p ∣ r.den := by
    have hk : roots.get k ∈ T.charpoly.roots :=
      Multiset.mem_toList.mp (List.get_mem roots k)
    obtain ⟨a, ha, b, hb, hab⟩ := hProv _ hk
    obtain ⟨ra, hra⟩ := hRat a ha
    obtain ⟨rb, hrb⟩ := hRat b hb
    have hCast : ((ra - rb : ℚ) : K) = roots.get k := by
      rw [Rat.cast_sub, hra, hrb, hab]
    have hNorm : ‖((ra - rb : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [← norm_algebraMap' K ((ra - rb : ℚ) : ℚ_[p]), map_ratCast, hCast, hab, sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans
        (max_le (hInt a ha) (by simpa only [norm_neg] using hInt b hb))
    exact ⟨ra - rb, hCast, not_dvd_den_of_padic_rat_norm_le_one p _ hNorm⟩
  choose a ha hDen using hRoot
  let s : Finset (Fin roots.length) := univ
  have hChar : T.charpoly = ∏ k ∈ s, (X - C ((a k : ℚ) : K)) := by
    simp only [s, ha]
    rw [← List.prod_ofFn]
    change T.charpoly = (List.ofFn (fun k : Fin roots.length => X - C roots[(k : ℕ)])).prod
    rw [List.ofFn_getElem_eq_map roots (fun x : K => X - C x)]
    rw [Polynomial.eq_prod_roots_of_monic_of_splits_id T.charpoly_monic hSplitT]
    conv_lhs => rw [← Multiset.coe_toList T.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hCard : s.card = Fintype.card J * Fintype.card J := by
    simp only [s, card_univ, Fintype.card_fin, roots, Multiset.length_toList]
    have h := Polynomial.natDegree_eq_card_roots hSplitT
    rw [Polynomial.map_id, Matrix.charpoly_natDegree_eq_dim, Fintype.card_prod] at h
    exact h.symm
  simpa only [hCard, Fintype.card_prod] using
    factorial_div_le_matrixPowerSeriesRadius_of_bounded_eulerReduction p G Y M B hB hG hY hY₀
      s a (fun k _ => hDen k) hChar

/-- A bounded unit Tate Euler system with rational p-integral residue exponents
has a positive ordinary-radius bound depending on the coefficient norm. -/
theorem factorial_pow_div_le_matrixPowerSeriesRadius_of_bounded_tateEuler
    [CompleteSpace K] [Fact (0 < (1 : ℝ≥0))] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (G : Matrix J J (TateDisk K 1)) (Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (B : ℝ≥0) (hB : 1 ≤ B) (hG : ∀ i j, ‖G i j‖ ≤ B)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ r : ℚ, (r : K) = a)
    (hInt : ∀ a ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a) :
    (padicFactorialRadius p : ℝ≥0∞) ^ (Fintype.card J * Fintype.card J) /
      (B : ℝ≥0∞) ^ (Fintype.card J * Fintype.card J) ≤
      matrixPowerSeriesRadius Y := by
  refine factorial_pow_div_le_matrixPowerSeriesRadius_of_bounded_rational_eulerReduction p
    ((TateDisk.taylor 1).mapMatrix G) Y M B hB ?_ hY ?_ hSplit hRat ?_
  · intro n i j
    simpa only [RingHom.mapMatrix_apply, NNReal.coe_one, one_pow, mul_one] using
      (TateDisk.weighted_taylor_coeff_le 1 (G i j) n).trans (hG i j)
  · ext i j : 1
    rw [Matrix.map_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun A : Matrix J J K => A i j) hY₀
  · intro a ha
    obtain ⟨z, rfl⟩ := hInt a ha
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [norm_one, mul_one] using
      (norm_smul_le z (1 : K)).trans (by simpa only [norm_one, mul_one] using PadicInt.norm_le_one z)

/-- The ordinary-radius bound for coefficientwise integral Euler data. -/
theorem factorial_pow_le_matrixPowerSeriesRadius_of_rational_eulerReduction
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ 1)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ r : ℚ, (r : K) = a)
    (hInt : ∀ a ∈ M.charpoly.roots, ‖a‖ ≤ 1) :
    (padicFactorialRadius p : ℝ≥0∞) ^ (Fintype.card J * Fintype.card J) ≤
      matrixPowerSeriesRadius Y := by
  simpa only [ENNReal.coe_one, one_pow, div_one] using
    factorial_pow_div_le_matrixPowerSeriesRadius_of_bounded_rational_eulerReduction p
      G Y M 1 le_rfl (by simpa only [NNReal.coe_one] using hG) hY hY₀ hSplit hRat hInt

/-- The uniform lower bound for a unit Tate Euler system with integral
coefficient entries and rational p-integral residue exponents. -/
theorem factorial_pow_le_matrixPowerSeriesRadius_of_integral_tateEuler
    [CompleteSpace K] [Fact (0 < (1 : ℝ≥0))] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (G : Matrix J J (TateDisk K 1)) (Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hG : ∀ i j, ‖G i j‖ ≤ 1)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ r : ℚ, (r : K) = a)
    (hInt : ∀ a ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a) :
    (padicFactorialRadius p : ℝ≥0∞) ^ (Fintype.card J * Fintype.card J) ≤
      matrixPowerSeriesRadius Y := by
  simpa only [ENNReal.coe_one, one_pow, div_one] using
    factorial_pow_div_le_matrixPowerSeriesRadius_of_bounded_tateEuler p
      G Y M 1 le_rfl (by simpa only [NNReal.coe_one] using hG) hY hY₀ hSplit hRat hInt

end EValuesFactorization
