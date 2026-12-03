import EValuesFactorization.ClearedLaurentEulerNormalization
import EValuesFactorization.NumberFieldEulerLargePrime
import EValuesFactorization.NumberFieldLaurentDenominators

/-! Large-prime coefficient integrality for the original Laurent Frobenius frame. -/

noncomputable section

open HahnSeries NumberField Finset StrictEUnit IsUltrametricDist
open scoped LaurentSeries PowerSeries Polynomial Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- A shifted polynomial gauge at a good place transports a coefficient
bound from a finite prefix of the regular power-series reduction. -/
theorem norm_laurentCoeff_le_of_integral_polynomial_shift
    (v : FinitePlace K) (l : ℕ) (Q : Matrix (Fin d) (Fin d) K[X])
    (V : Matrix (Fin d) (Fin d) K⟦X⟧) (Z : Matrix (Fin d) (Fin d) K⸨X⸩)
    (hShift : (ofPowerSeries ℤ K).mapMatrix (Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * V) =
      single (l : ℤ) (1 : K) • Z)
    (hQ : ∀ k i j, ‖finitePlacePadicEmbedding v ((Q i j).coeff k)‖ ≤ 1) (s : ℤ)
    (q : ℕ) (hs : s + l ≤ q) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ k ≤ n + q, ∀ i j, ‖finitePlacePadicEmbedding v (PowerSeries.coeff K k (V i j))‖ ≤ C) :
    ∀ m ≤ n, ∀ i j, ‖finitePlacePadicEmbedding v ((Z i j).coeff (s + (m : ℤ)))‖ ≤ C := by
  intro m hm i j
  let W := Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * V
  let z := s + (m : ℤ)
  have hCoeff : (ofPowerSeries ℤ K (W i j)).coeff (z + l) = (Z i j).coeff z := by
    have h := congrArg (fun A : Matrix (Fin d) (Fin d) K⸨X⸩ => (A i j).coeff (z + l)) hShift
    change (ofPowerSeries ℤ K (W i j)).coeff (z + l) =
      (single (l : ℤ) (1 : K) * Z i j).coeff (z + l) at h
    rwa [HahnSeries.coeff_single_mul_add, one_mul] at h
  change ‖finitePlacePadicEmbedding v ((Z i j).coeff z)‖ ≤ C
  rw [← hCoeff]
  by_cases hk : 0 ≤ z + l
  · obtain ⟨k, hkEq⟩ := Int.eq_ofNat_of_zero_le hk
    have hkn : k ≤ n + q := by dsimp [z] at hkEq; omega
    rw [hkEq, ofPowerSeries_apply_coeff]
    change ‖finitePlacePadicEmbedding v
      (PowerSeries.coeff K k ((Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * V) i j))‖ ≤ C
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      map_sum, PowerSeries.coeff_mul, map_mul, Polynomial.coeff_coe]
    apply norm_sum_le_of_forall_le_of_nonneg hC
    intro a _
    apply norm_sum_le_of_forall_le_of_nonneg hC
    intro u hu
    have hIdx := mem_antidiagonal.mp hu
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hQ _ _ _)).trans (hV _ (by omega) _ _)
  · rw [powerSeries_laurent_coeff_neg _ _ (lt_of_not_ge hk), map_zero, norm_zero]
    exact hC

set_option maxHeartbeats 1500000 in
/-- The actual Laurent prefactor and its inverse are coefficientwise integral
outside a finite exceptional set and an affine prime cutoff. This supplies
the large-prime input of the common-denominator assembly. -/
theorem exists_finitePlace_laurent_largePrime_integral
    (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X]) (hT₀ : T.coeff 0 ≠ 0)
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (M : Matrix (Fin d) (Fin d) K)
    (hEq : ofPowerSeries ℤ K (T : K⟦X⟧) •
      ((Y : Matrix (Fin d) (Fin d) K⸨X⸩).map laurentEuler +
        (Y : Matrix (Fin d) (Fin d) K⸨X⸩) * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U *
        (Y : Matrix (Fin d) (Fin d) K⸨X⸩))
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∃ (bad : Finset (FinitePlace K)) (A : ℕ) (s : ℤ), 0 < A ∧
      ∀ n v, v ∉ bad → A * (n + 1) < finitePlaceRationalPrime v →
        ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤ 1 := by
  classical
  obtain ⟨L, U', Z, hZ₀, hFactor, hZ, _⟩ := exists_normalized_clearedLaurentEuler_equation T U Y M hEq
  have hUnitZ : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hZ₀, Matrix.det_one]; exact isUnit_one))
  obtain ⟨V, hV⟩ := hUnitZ
  let W : Matrix (Fin d) (Fin d) K⟦X⟧ := ↑V⁻¹
  have hZW : Z * W = 1 := hV ▸ V.mul_inv
  have hVLocal := exists_finitePlace_clearedEuler_largePrime_integral T U' hT₀ Z W M hZW hZ₀ hZ hSplit hRat
  obtain ⟨badZ, A, hA, hLarge⟩ := hVLocal
  let P : Matrix (Fin d) (Fin d) (LaurentPolynomial K) := L
  let R : Matrix (Fin d) (Fin d) (LaurentPolynomial K) := ↑L⁻¹
  let ψ := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := Fin d)
  let φ := (ofPowerSeries ℤ K).mapMatrix (m := Fin d)
  let τ := Polynomial.coeToPowerSeries.ringHom (R := K)
  have hInv : (↑Y⁻¹ : Matrix (Fin d) (Fin d) K⸨X⸩) = φ W * ψ R := by
    apply Y.isUnit.mul_left_cancel
    change (Y : Matrix (Fin d) (Fin d) K⸨X⸩) * (↑Y⁻¹ : Matrix (Fin d) (Fin d) K⸨X⸩) =
      (Y : Matrix (Fin d) (Fin d) K⸨X⸩) * (φ W * ψ R)
    rw [Y.mul_inv, hFactor]
    change 1 = (ψ P * φ Z) * (φ W * ψ R)
    rw [mul_assoc, ← mul_assoc (φ Z) (φ W), ← map_mul, hZW, map_one, one_mul,
      ← map_mul, show P * R = 1 from L.mul_inv, map_one]
  obtain ⟨l, Q, hQ⟩ := exists_polynomialMatrix_of_laurent_shift P
  obtain ⟨li, Qi, hQi⟩ := exists_polynomialMatrix_of_laurent_shift Rᵀ
  let s : ℤ := -((max l li : ℕ) : ℤ)
  have hShift : φ (τ.mapMatrix Q * Z) =
      single (l : ℤ) (1 : K) • (Y : Matrix (Fin d) (Fin d) K⸨X⸩) := by
    rw [map_mul, hQ, Matrix.smul_mul, hFactor]
  have hShiftInv : φ (τ.mapMatrix Qi * Wᵀ) =
      single (li : ℤ) (1 : K) • (↑Y⁻¹ : Matrix (Fin d) (Fin d) K⸨X⸩)ᵀ := by
    rw [map_mul, hQi, Matrix.smul_mul, hInv, Matrix.transpose_mul]
    rfl
  obtain ⟨badQ, hQPlace⟩ := exists_finitePlace_unitGaussNorm (univ : Finset (Fin d × Fin d))
    (fun ij => Q ij.1 ij.2)
  obtain ⟨badQi, hQiPlace⟩ := exists_finitePlace_unitGaussNorm (univ : Finset (Fin d × Fin d))
    (fun ij => Qi ij.1 ij.2)
  refine ⟨(badZ ∪ badQ) ∪ badQi, A, s, hA, ?_⟩
  intro n v hv hPrime
  have hNormQ (k : ℕ) (i j : Fin d) : ‖finitePlacePadicEmbedding v ((Q i j).coeff k)‖ ≤ 1 := by
    have hGood := hQPlace v (fun h => hv (mem_union_left _ (mem_union_right _ h))) (i, j) (mem_univ _)
    exact_mod_cast (show ‖finitePlacePadicEmbedding v ((Q i j).coeff k)‖₊ ≤ 1 by
      simpa only [one_pow, mul_one, finitePlacePolynomial, Polynomial.coeff_map] using
        (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v (Q i j)) k).trans hGood)
  have hNormQi (k : ℕ) (i j : Fin d) : ‖finitePlacePadicEmbedding v ((Qi i j).coeff k)‖ ≤ 1 := by
    have hGood := hQiPlace v (fun h => hv (mem_union_right _ h)) (i, j) (mem_univ _)
    exact_mod_cast (show ‖finitePlacePadicEmbedding v ((Qi i j).coeff k)‖₊ ≤ 1 by
      simpa only [one_pow, mul_one, finitePlacePolynomial, Polynomial.coeff_map] using
        (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v (Qi i j)) k).trans hGood)
  have hBound := hLarge n v (fun h => hv (mem_union_left _ (mem_union_left _ h))) hPrime
  have hs : s + (l : ℤ) ≤ 0 := by
    have h : (l : ℤ) ≤ (max l li : ℕ) := by exact_mod_cast le_max_left l li
    dsimp [s]
    omega
  have hsi : s + (li : ℤ) ≤ 0 := by
    have h : (li : ℤ) ≤ (max l li : ℕ) := by exact_mod_cast le_max_right l li
    dsimp [s]
    omega
  have hY := norm_laurentCoeff_le_of_integral_polynomial_shift v l Q Z Y hShift hNormQ s 0 hs n zero_le_one
    (fun m hm i j => (hBound m hm i j).1)
  have hYi := norm_laurentCoeff_le_of_integral_polynomial_shift v li Qi Wᵀ
    (↑Y⁻¹ : Matrix (Fin d) (Fin d) K⸨X⸩)ᵀ hShiftInv hNormQi s 0 hsi n zero_le_one
    (fun m hm i j => (hBound m hm j i).2)
  rintro m hm ⟨b, i, j⟩
  rw [finitePlaceLaurentUnit_laurentUnitCoeff]
  cases b
  · simpa only [laurentUnitCoeff, Bool.false_eq_true, if_false] using hY m hm i j
  · simpa only [laurentUnitCoeff, if_true, Matrix.transpose_apply] using hYi m hm j i

end EValuesFactorization
