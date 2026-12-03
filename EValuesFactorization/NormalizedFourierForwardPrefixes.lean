import EValuesFactorization.LaurentMatrixNormalization
import EValuesFactorization.NormalizedRationalSeriesDenominators

/-! Prefix denominators transfer through the inverse finite Laurent gauge of the Fourier frame. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

omit [NumberField K] in
private theorem laurentPolynomialToSeries_eq_sum_support
    (u : LaurentPolynomial K) :
    laurentPolynomialToSeries u = ∑ l ∈ u.support, single l (u l) := by
  classical
  apply HahnSeries.ext
  funext n
  rw [laurentPolynomialToSeries_coeff, HahnSeries.coeff_sum]
  by_cases hn : n ∈ u.support
  · rw [Finset.sum_eq_single n]
    · exact (coeff_single_same _ _).symm
    · intro l _ hl
      simp [coeff_single, hl, Ne.symm hl]
    · exact fun h => (h hn).elim
  · rw [Finsupp.not_mem_support_iff.mp hn]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    have h : n ≠ l := fun he => hn (he.symm ▸ hl)
    simp [coeff_single, h]

/-- In the actual finite Laurent normalization, prefixes of the forward
prefactor give prefixes of the normalized ordinary power-series frame. The
inverse Laurent gauge costs a fixed multiplier and a fixed additive cutoff. -/
theorem exists_normalizedFourierFrame_forward_prefix_multiplier
    (L : (Matrix ι ι (LaurentPolynomial K))ˣ)
    (V : Matrix ι ι K⸨X⸩) (Z : Matrix ι ι K⟦X⟧)
    (hFactor : V = laurentPolynomialToSeries.toRingHom.mapMatrix L.val * (ofPowerSeries ℤ K).mapMatrix Z) :
    ∃ (C r : ℕ), 0 < C ∧ ∀ N D : ℕ,
      (∀ i j (l : ℤ), l ≤ ((N + r : ℕ) : ℤ) → IsIntegral ℤ ((D : K) * (V i j).coeff l)) →
      ∀ n ≤ N, ∀ i j, IsIntegral ℤ ((↑(C * D) : K) * PowerSeries.coeff K n (Z i j)) := by
  classical
  let U := (L⁻¹).val
  let φ : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι K⸨X⸩ :=
    laurentPolynomialToSeries.toRingHom.mapMatrix
  have hZ : (ofPowerSeries ℤ K).mapMatrix Z = φ U * V := by
    rw [hFactor]
    change (ofPowerSeries ℤ K).mapMatrix Z = φ L.inv * (φ L.val * (ofPowerSeries ℤ K).mapMatrix Z)
    have hInv : L.inv * L.val = 1 := L.inv_mul
    rw [← mul_assoc, ← map_mul, hInv, map_one, one_mul]
  let E := (Finset.univ : Finset (ι × ι)).biUnion fun ij => (U ij.1 ij.2).support
  let r := E.sup Int.natAbs
  let S : Finset K := (Finset.univ : Finset (ι × ι)).biUnion fun ij =>
    (U ij.1 ij.2).support.image (U ij.1 ij.2)
  obtain ⟨C, hC, hCoeffs⟩ := exists_positive_integral_multiplier_finset S
  refine ⟨C, r, hC, fun N D hV n hn i j => ?_⟩
  have hCoeff : PowerSeries.coeff K n (Z i j) = ((φ U * V) i j).coeff (n : ℤ) :=
    (ofPowerSeries_apply_coeff (Z i j) n).symm.trans
      (congrArg (fun M : Matrix ι ι K⸨X⸩ => (M i j).coeff (n : ℤ)) hZ)
  rw [hCoeff, Matrix.mul_apply, HahnSeries.coeff_sum, Finset.mul_sum]
  apply IsIntegral.sum
  intro k _
  change IsIntegral ℤ ((↑(C * D) : K) * (laurentPolynomialToSeries (U i k) * V k j).coeff (n : ℤ))
  rw [laurentPolynomialToSeries_eq_sum_support, Finset.sum_mul, HahnSeries.coeff_sum, Finset.mul_sum]
  apply IsIntegral.sum
  intro l hl
  have hlE : l ∈ E := Finset.mem_biUnion.mpr ⟨(i, k), Finset.mem_univ _, hl⟩
  have hlr : l.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) hlE
  have hlAbs : -(l.natAbs : ℤ) ≤ l := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le l
  have hlCut : (n : ℤ) - l ≤ ((N + r : ℕ) : ℤ) := by omega
  have hlS : U i k l ∈ S := Finset.mem_biUnion.mpr
    ⟨(i, k), Finset.mem_univ _, Finset.mem_image_of_mem (U i k) hl⟩
  rw [show (single l (U i k l) * V k j).coeff (n : ℤ) =
      U i k l * (V k j).coeff ((n : ℤ) - l) by
    conv_lhs => rw [show (n : ℤ) = ((n : ℤ) - l) + l by omega, coeff_single_mul_add]]
  convert (hCoeffs _ hlS).mul (hV k j _ hlCut) using 1
  push_cast
  ring

end EValuesFactorization
