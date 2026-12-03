import EValuesFactorization.NumberFieldPadicCompletion
import EValuesFactorization.NumberFieldFinitePlaceIntegrality
import EValuesFactorization.PolynomialPowerSeriesPrefixGauss

/-! Clearing polynomial matrix coefficients from two finite solution prefixes. -/

noncomputable section

open NumberField Polynomial
open scoped NNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- A positive integer clearing both solution prefixes through twice the
degree bound clears the polynomial matrix after a fixed power. -/
theorem isIntegral_polynomialMatrixCoeff_of_mul_prefix
    {N d : ℕ} (hd : 0 < d)
    (Q : Matrix (Fin r) (Fin r) K[X]) (hQ : ∀ i j, (Q i j).natDegree ≤ N)
    (Z W : Matrix (Fin r) (Fin r) K⟦X⟧) (hMul : Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * Z = W)
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1)
    (hZ : ∀ n ≤ 2 * N, ∀ i j, IsIntegral ℤ ((d : K) * PowerSeries.coeff K n (Z i j)))
    (hW : ∀ n ≤ 2 * N, ∀ i j, IsIntegral ℤ ((d : K) * PowerSeries.coeff K n (W i j))) :
    ∀ i j n, IsIntegral ℤ (((d ^ (2 * r) : ℕ) : K) * (Q i j).coeff n) := by
  intro i j n
  apply (isIntegral_iff_finitePlace_le_one _).mpr
  intro v
  apply (norm_finitePlacePadicEmbedding_le_one_iff v _).mp
  let F := FinitePlacePadicCompletion v
  let φ := finitePlacePadicEmbedding v
  let ψ := PowerSeries.map φ
  let Qv := Q.map (Polynomial.map φ)
  let Zv := ψ.mapMatrix Z
  let Wv := ψ.mapMatrix W
  let H : ℝ≥0 := ‖(d : F)‖₊⁻¹
  have hdNorm : 0 < ‖(d : F)‖₊ :=
    show 0 < ‖(d : F)‖ from norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hd.ne')
  have hH : 1 ≤ H := one_le_inv_iff₀.mpr ⟨hdNorm, IsUltrametricDist.nnnorm_natCast_le_one F d⟩
  have hMapQ : ψ.mapMatrix (Polynomial.coeToPowerSeries.ringHom.mapMatrix Q) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix Qv := by
    ext a b : 1
    apply PowerSeries.ext
    intro k
    change PowerSeries.coeff F k (PowerSeries.map φ (Q a b : K⟦X⟧)) =
      PowerSeries.coeff F k ((Q a b).map φ : F⟦X⟧)
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  have hMulv : Polynomial.coeToPowerSeries.ringHom.mapMatrix Qv * Zv = Wv := by
    change _ * ψ.mapMatrix Z = ψ.mapMatrix W
    rw [← hMapQ, ← map_mul, hMul]
  have hZv₀ : (PowerSeries.constantCoeff F).mapMatrix Zv = 1 := by
    ext a b : 1
    have hEntry : PowerSeries.constantCoeff K (Z a b) = (1 : Matrix (Fin r) (Fin r) K) a b :=
      congrArg (fun M : Matrix (Fin r) (Fin r) K => M a b) hZ₀
    change PowerSeries.constantCoeff F (PowerSeries.map φ (Z a b)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hEntry]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hPrefix (f : K⟦X⟧) (k : ℕ) (hI : IsIntegral ℤ ((d : K) * PowerSeries.coeff K k f)) :
      ‖PowerSeries.coeff F k (PowerSeries.map φ f)‖₊ ≤ H := by
    have h := (norm_finitePlacePadicEmbedding_le_one_iff v _).mpr ((isIntegral_iff_finitePlace_le_one _).mp hI v)
    change ‖φ ((d : K) * PowerSeries.coeff K k f)‖ ≤ 1 at h
    rw [map_mul, map_natCast, norm_mul, mul_comm] at h
    have hNN : ‖φ (PowerSeries.coeff K k f)‖₊ * ‖(d : F)‖₊ ≤ 1 := NNReal.coe_le_coe.mp h
    rw [PowerSeries.coeff_map]
    simpa only [H, one_mul] using (le_mul_inv_iff₀ hdNorm).mpr hNN
  have hDegree (a b : Fin r) : (Qv a b).natDegree ≤ N := Polynomial.natDegree_map_le.trans (hQ a b)
  have hNv := gaussNNNorm_one_le_of_matrix_mul_prefix Qv hDegree Zv Wv hMulv hZv₀ hH
    (fun k hk a b => hPrefix (Z a b) k (hZ k hk a b))
    (fun k hk a b => hPrefix (W a b) k (hW k hk a b)) i j
  rw [Fintype.card_fin] at hNv
  have hCoeff : ‖φ ((Q i j).coeff n)‖₊ ≤ H ^ (2 * r) := by
    have h := (gaussNNNorm_coeff_le 1 (Qv i j) n).trans hNv
    simpa only [Qv, Matrix.map_apply, Polynomial.coeff_map, one_pow, mul_one] using h
  have hInt : ‖φ (((d ^ (2 * r) : ℕ) : K) * (Q i j).coeff n)‖₊ ≤ 1 := by
    rw [map_mul, map_natCast, Nat.cast_pow, nnnorm_mul, nnnorm_pow]
    calc
      _ ≤ ‖(d : F)‖₊ ^ (2 * r) * H ^ (2 * r) := mul_le_mul_left' hCoeff _
      _ = 1 := by rw [← mul_pow, show ‖(d : F)‖₊ * H = 1 from mul_inv_cancel₀ hdNorm.ne', one_pow]
  exact_mod_cast hInt

end EValuesFactorization
