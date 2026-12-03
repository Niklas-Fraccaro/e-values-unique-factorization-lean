import EValuesFactorization.ArchimedeanEulerConjugateBounds
import EValuesFactorization.EulerCommutatorSpectrum
import EValuesFactorization.NumberFieldLaurentGoodPlaces

/-! The integral part of the denominator estimate at primes beyond the degree cutoff. -/

noncomputable section

open Finset NumberField Polynomial StrictEUnit IsUltrametricDist
open scoped PowerSeries NNReal

namespace EValuesFactorization

private theorem padic_norm_intCast_eq_one_of_lt_prime
    (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : a ≠ 0) (hSize : a.natAbs < p) :
    ‖(a : ℚ_[p])‖ = 1 := by
  have hDvd : ¬ (p : ℤ) ∣ a := by
    rw [Int.natCast_dvd]
    exact fun h => (Nat.not_le_of_lt hSize) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h)
  rw [Padic.norm_eq_zpow_neg_valuation (p := p) (Int.cast_ne_zero.mpr ha),
    Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hDvd]
  simp

private theorem padic_norm_nat_sub_rat_eq_one
    (p : ℕ) [Fact p.Prime] (a : ℚ) (A n m : ℕ) (hA : a.den + a.num.natAbs ≤ A)
    (hm : m ≤ n) (hNonresonant : A < m) (hp : A * (n + 1) < p) :
    ‖(m : ℚ_[p]) - (a : ℚ_[p])‖ = 1 := by
  let t : ℤ := (m : ℤ) * a.den - a.num
  have ht₀ : t ≠ 0 := by
    have hNum : a.num < (m : ℤ) := by
      have h := (show a.num.natAbs ≤ A by omega).trans_lt hNonresonant
      have h' : (a.num.natAbs : ℤ) < m := by exact_mod_cast h
      have hLe : a.num ≤ (a.num.natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact le_abs_self _
      exact hLe.trans_lt h'
    have hDen : (1 : ℤ) ≤ a.den := by exact_mod_cast a.pos
    have hMul : (m : ℤ) ≤ (m : ℤ) * a.den := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hDen (Int.natCast_nonneg m)
    exact sub_ne_zero.mpr (hNum.trans_le hMul).ne'
  have ht : t.natAbs < p := by
    apply lt_of_le_of_lt _ hp
    calc
      _ ≤ m * a.den + a.num.natAbs := by
        simpa [t, sub_eq_add_neg, Int.natAbs_mul] using
          Int.natAbs_add_le ((m : ℤ) * a.den) (-a.num)
      _ ≤ (a.den + a.num.natAbs) * (n + 1) := by
        rw [add_mul, mul_comm m]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (hm.trans (Nat.le_succ n)))
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      _ ≤ A * (n + 1) := Nat.mul_le_mul_right _ hA
  have hDenLt : a.den < p := by
    apply lt_of_le_of_lt _ hp
    exact (show a.den ≤ A by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hDen : (a.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hEq : (m : ℚ_[p]) - (a : ℚ_[p]) = (t : ℚ_[p]) / (a.den : ℚ_[p]) := by
    apply (eq_div_iff hDen).mpr
    have hNum : (a : ℚ_[p]) * (a.den : ℚ_[p]) = (a.num : ℚ_[p]) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hDen]
    rw [sub_mul, hNum]
    simp only [t, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [hEq, norm_div, padic_norm_intCast_eq_one_of_lt_prime p t ht₀ ht]
  have hDenNorm : ‖(a.den : ℚ_[p])‖ = 1 := by
    simpa only [Int.cast_natCast] using padic_norm_intCast_eq_one_of_lt_prime p (a.den : ℤ)
      (Int.natCast_ne_zero.mpr a.den_nz) (by simpa using hDenLt)
  rw [hDenNorm, div_one]

section Local

variable {L J : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [Fintype J] [DecidableEq J]

/-- Dividing an integral cleared Euler equation by a denominator with
unit constant coefficient produces a coefficientwise integral connection. -/
theorem exists_integral_eulerMatrix_of_cleared
    (T : L[X]) (U : Matrix J J L[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1)
    (hU : ∀ n i j, ‖(U i j).coeff n‖₊ ≤ 1) (Y : Matrix J J L⟦X⟧) (M : Matrix J J L)
    (hEq : (T : L⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C L).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) :
    ∃ G : Matrix J J L⟦X⟧, (∀ n i j, ‖PowerSeries.coeff L n (G i j)‖ ≤ 1) ∧
      Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C L).mapMatrix M := by
  let S : L⟦X⟧ := T
  have hS₀ : ‖PowerSeries.constantCoeff L S‖₊ = 1 := by
    simpa only [S, Polynomial.constantCoeff_coe] using hT₀
  have hS : PowerSeries.constantCoeff L S ≠ 0 := fun h => by simp [h] at hS₀
  let G : Matrix J J L⟦X⟧ := fun i j => S⁻¹ * (U i j : L⟦X⟧)
  have hTG : S • G = Polynomial.coeToPowerSeries.ringHom.mapMatrix U := by
    ext i j : 1
    change S * (S⁻¹ * (U i j : L⟦X⟧)) = _
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hS, one_mul]
    rfl
  have hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C L).mapMatrix M := by
    apply eq_sub_of_add_eq
    rw [← hTG, Matrix.smul_mul] at hEq
    ext i j : 1
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hS)).mul_left_cancel
      (congrArg (fun A : Matrix J J L⟦X⟧ => A i j) hEq)
  refine ⟨G, fun n i j => ?_, hY⟩
  have hInv (m : ℕ) : ‖PowerSeries.coeff L m S⁻¹‖₊ ≤ 1 := by
    have h := powerSeries_inv_weightedCoeff_le_of_dominantConstant S 1 hS (fun k => by
      simpa only [one_pow, mul_one, hS₀, S, Polynomial.coeff_coe] using hT k) m
    simpa only [one_pow, mul_one, hS₀, inv_one] using h
  change ‖PowerSeries.coeff L n (S⁻¹ * (U i j : L⟦X⟧))‖ ≤ 1
  rw [PowerSeries.coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro u _
  rw [norm_mul, Polynomial.coeff_coe]
  exact mul_le_one₀ (by exact_mod_cast hInv u.1) (norm_nonneg _) (by exact_mod_cast hU u.2 i j)

end Local

section NumberField

variable {K J : Type*} [Field K] [NumberField K] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1800000 in
/-- The first coefficients of a normalized regular-singular reduction, and
those of its inverse, are integral at good primes above an affine bound
in the order of the coefficient. -/
theorem exists_finitePlace_clearedEuler_largePrime_integral
    (T : K[X]) (U : Matrix J J K[X]) (hT₀ : T.coeff 0 ≠ 0)
    (Y W : Matrix J J K⟦X⟧) (M : Matrix J J K) (hYW : Y * W = 1)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∃ (bad : Finset (FinitePlace K)) (A : ℕ), 0 < A ∧
      ∀ n v, v ∉ bad → A * (n + 1) < finitePlaceRationalPrime v →
        ∀ m ≤ n, ∀ i j,
          ‖finitePlacePadicEmbedding v (PowerSeries.coeff K m (Y i j))‖ ≤ 1 ∧
          ‖finitePlacePadicEmbedding v (PowerSeries.coeff K m (W i j))‖ ≤ 1 := by
  classical
  let D := eulerCommutatorMatrix M
  obtain ⟨hSplitD, hDifference⟩ := eulerCommutatorMatrix_splits_and_root_differences M hSplit
  let roots := D.charpoly.roots.toList
  have hGet (k : Fin roots.length) : ∃ q : ℚ, (q : K) = roots.get k := by
    have hk : roots.get k ∈ D.charpoly.roots :=
      Multiset.mem_toList.mp (List.get_mem roots k)
    obtain ⟨a, ha, b, hb, hab⟩ := hDifference _ hk
    obtain ⟨ra, hra⟩ := hRat a ha
    obtain ⟨rb, hrb⟩ := hRat b hb
    exact ⟨ra - rb, by rw [Rat.cast_sub, hra, hrb, hab]⟩
  choose a ha using hGet
  let s : Finset (Fin roots.length) := univ
  have hChar : D.charpoly = ∏ k ∈ s, (X - C ((a k : ℚ) : K)) := by
    simp only [s, ha]
    rw [← List.prod_ofFn]
    change D.charpoly = (List.ofFn (fun k : Fin roots.length => X - C roots[(k : ℕ)])).prod
    rw [List.ofFn_getElem_eq_map roots (fun x : K => X - C x)]
    rw [Polynomial.eq_prod_roots_of_monic_of_splits_id D.charpoly_monic hSplitD]
    conv_lhs => rw [← Multiset.coe_toList D.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  let A := max 1 (s.sup fun k => (a k).den + (a k).num.natAbs)
  let t := (range (A + 1)).product (univ : Finset (J × J))
  obtain ⟨badT, hT⟩ := exists_finitePlace_good_laurent_clearing T hT₀ M
  obtain ⟨badU, hU⟩ := exists_finitePlace_unitGaussNorm (univ : Finset (J × J))
    (fun ij => U ij.1 ij.2)
  obtain ⟨badY, hInitial⟩ := exists_finitePlace_exceptional_for_coefficients t
    (fun mj => PowerSeries.coeff K mj.1 (Y mj.2.1 mj.2.2))
  refine ⟨(badT ∪ badU) ∪ badY, A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro n v hv hPrime
  let L := FinitePlacePadicCompletion v
  let p := finitePlaceRationalPrime v
  let f := finitePlacePadicEmbedding v
  let Tᵥ := T.map f
  let Uᵥ := (Polynomial.mapRingHom f).mapMatrix U
  let Yᵥ := (PowerSeries.map f).mapMatrix Y
  let Wᵥ := (PowerSeries.map f).mapMatrix W
  let Mᵥ := f.mapMatrix M
  obtain ⟨hTᵥ₀, hTᵥ, _⟩ := hT v (fun h => hv (mem_union_left _ (mem_union_left _ h)))
  have hUᵥ (m : ℕ) (i j : J) : ‖(Uᵥ i j).coeff m‖₊ ≤ 1 := by
    have hGood := hU v (fun h => hv (mem_union_left _ (mem_union_right _ h))) (i, j) (mem_univ _)
    change ‖(finitePlacePolynomial v (U i j)).coeff m‖₊ ≤ 1
    simpa only [one_pow, mul_one] using
      (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v (U i j)) m).trans hGood
  obtain ⟨hYᵥ₀, hEqᵥ⟩ := clearedEulerReduction_map_coefficients f T U Y M hY₀ hEq
  obtain ⟨G, hG, hY⟩ := exists_integral_eulerMatrix_of_cleared Tᵥ Uᵥ hTᵥ₀ hTᵥ hUᵥ Yᵥ Mᵥ hEqᵥ
  have hOne (m : ℕ) (hmA : A < m) (hm : m ≤ n) :
      ‖(Matrix.scalar (J × J) (m : L) - eulerCommutatorMatrix Mᵥ).det‖ = 1 := by
    have hMap : f.mapMatrix (Matrix.scalar (J × J) (m : K) - D) =
        Matrix.scalar (J × J) (m : L) - eulerCommutatorMatrix Mᵥ := by
      ext i j : 1
      simp only [RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        D, Mᵥ, eulerCommutatorMatrix, Matrix.of_apply, map_sub]
      by_cases h : i = j <;> by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
        simp [h, h₁, h₂]
    rw [← hMap, ← RingHom.map_det, det_scalar_sub_eq_eval_charpoly, hChar, eval_prod, map_prod, norm_prod]
    simp only [eval_sub, eval_X, eval_C]
    apply Finset.prod_eq_one
    intro k hk
    rw [← Rat.cast_natCast, ← Rat.cast_sub, norm_finitePlacePadicEmbedding,
      finitePlacePadicAbsoluteValue_ratCast, Rat.cast_sub, Rat.cast_natCast]
    exact padic_norm_nat_sub_rat_eq_one p (a k) A n m
      ((le_sup (f := fun k => (a k).den + (a k).num.natAbs) hk).trans (le_max_right _ _)) hm hmA hPrime
  have hInit (m : ℕ) (hm : m ≤ A) (i j : J) : ‖PowerSeries.coeff L m (Yᵥ i j)‖ ≤ 1 := by
    change ‖PowerSeries.coeff L m (PowerSeries.map f (Y i j))‖ ≤ 1
    rw [PowerSeries.coeff_map, norm_finitePlacePadicEmbedding_le_one_iff]
    exact hInitial v (fun h => hv (mem_union_right _ h)) (m, i, j)
      (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm), mem_univ _⟩)
  have hYᵥCoeff₀ : Yᵥ.map (PowerSeries.coeff L 0) = 1 := by
    ext i j : 1
    change PowerSeries.coeff L 0 (Yᵥ i j) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun A : Matrix J J L => A i j) hYᵥ₀
  have hCoeff := norm_eulerReduction_coeff_le_one_of_unit_det G Yᵥ Mᵥ hY
    hYᵥCoeff₀ hG A n hInit hOne
  have hYᵥWᵥ : Yᵥ * Wᵥ = 1 := by
    change (PowerSeries.map f).mapMatrix Y * (PowerSeries.map f).mapMatrix W = 1
    rw [← map_mul, hYW, map_one]
  have hInv := norm_coeff_matrix_rightInverse_le_one_of_prefix Yᵥ Wᵥ hYᵥWᵥ hYᵥCoeff₀ n hCoeff
  intro m hm i j
  simpa only [Yᵥ, Wᵥ, RingHom.mapMatrix_apply, PowerSeries.coeff_map]
    using ⟨hCoeff m hm i j, hInv m hm i j⟩

end NumberField

end EValuesFactorization
