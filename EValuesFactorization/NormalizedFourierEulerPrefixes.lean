import EValuesFactorization.ChristolFallingCoefficients
import EValuesFactorization.NormalizedRationalSeriesDenominators
import LogJetLCMExponential

/-! Prefix bounds for the divided Euler connection times its actual nilpotent frame. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

local notation "ι" => Fin r
local notation "PS" => K⟦X⟧

omit [NumberField K] in
private theorem shiftedResidueFallingProduct_eq_aeval
    (M : Matrix ι ι K) (m n : ℕ) :
    shiftedResidueFallingProduct M m n = aeval (M + (m : K) • 1) (descPochhammer K n) := by
  induction n with
  | zero => simp [shiftedResidueFallingProduct]
  | succ n ih =>
      rw [shiftedResidueFallingProduct, ih, descPochhammer_succ_right, map_mul, map_sub,
        aeval_X, aeval_natCast, sub_smul, ← add_sub_assoc]
      rw [← map_natCast (algebraMap K (Matrix ι ι K)), Algebra.algebraMap_eq_smul_one]

omit [NumberField K] in
private theorem aeval_nilpotent_eq_sum (M : Matrix ι ι K) (d : ℕ) (hM : M ^ d = 0)
    (P : K[X]) :
    aeval M P = ∑ k ∈ Finset.range d, P.coeff k • M ^ k := by
  let e := max d (P.natDegree + 1)
  have he : P.natDegree < e := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  rw [aeval_eq_sum_range' he]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
  intro k _ hk
  have hdk : d ≤ k := Nat.le_of_not_gt fun hlt => hk (Finset.mem_range.mpr hlt)
  rw [pow_eq_zero_of_le hdk hM, smul_zero]

omit [NumberField K] in
private theorem coeff_eulerDividedConnection_mul_frame_falling_symbol
    (G Z : Matrix ι ι PS) (M : Matrix ι ι K)
    (hZ : Z.map powerSeriesEuler = G * Z - Z * (PowerSeries.C K).mapMatrix M)
    (m n : ℕ) :
    (powerSeriesEulerDividedConnection G n * Z).map (PowerSeries.coeff K m) =
      Z.map (PowerSeries.coeff K m) *
        aeval M ((normalizedFallingSymbol n).comp (X + Polynomial.C (m : K))) := by
  rw [coeff_eulerDividedConnection_mul_reduction G Z M hZ, shiftedResidueFallingProduct_eq_aeval,
    aeval_comp, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    normalizedFallingSymbol, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Matrix.mul_smul]

/-- In a normalized Euler frame with nilpotent residue, the coefficients of
the divided connection times the forward frame inherit the frame's common
prefix denominators at a geometric cost. -/
theorem exists_eulerDividedConnection_mul_frame_prefix_multiplier
    (G Z : Matrix ι ι PS) (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hZ : Z.map powerSeriesEuler = G * Z - Z * (PowerSeries.C K).mapMatrix M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ c : ℕ, (∀ m ≤ N, ∀ i j, IsIntegral ℤ ((c : K) * PowerSeries.coeff K m (Z i j))) →
      ∀ m ≤ N, ∀ n ≤ N, ∀ i j, IsIntegral ℤ ((D : K) * (c : K) *
        PowerSeries.coeff K m ((powerSeriesEulerDividedConnection G n * Z) i j)) := by
  classical
  obtain ⟨d, hd⟩ := hNil
  let S : Finset K := ((Finset.range d).product (Finset.univ : Finset (ι × ι))).image
    fun x => (M ^ x.1) x.2.1 x.2.2
  obtain ⟨C, hC, hM⟩ := exists_positive_integral_multiplier_finset S
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨(C : ℝ) * 16 ^ d, one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (by norm_num)), fun N => ?_⟩
  let L := logJetLCM N
  refine ⟨C * L ^ d, Nat.mul_pos hC (pow_pos (logJetLCM_pos N) _), ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
    apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · simpa only [pow_one] using (pow_le_pow_right₀ hC₁ (Nat.succ_le_succ (Nat.zero_le N)))
    · rw [pow_right_comm]
      exact pow_le_pow_left₀ (by positivity) ((logJetLCM_real_le_sixteen_pow N).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))) d
  · intro c hInput m hm n hn i j
    let P := (normalizedFallingSymbol (K := K) n).comp (X + Polynomial.C (m : K))
    have hJet (k : ℕ) (hk : k < d) : IsIntegral ℤ ((L : K) ^ d * P.coeff k) := by
      have h := normalizedFallingSymbol_translate_dilate_integral (m : K) (1 : K) L N n hn
        (logJetLCM_dvd N) (fun u _ => by
          rw [one_mul, Ring.choose_natCast]
          exact ordinaryJet_natCast_integral (K := K) _) k
      have hSub : (normalizedFallingSymbol (K := K) n).comp (Polynomial.C (L : K) * X + Polynomial.C (m : K)) =
          P.comp (Polynomial.C (L : K) * X) := by
        rw [show P = (normalizedFallingSymbol (K := K) n).comp (X + Polynomial.C (m : K)) by rfl,
          comp_assoc, add_comp, X_comp, C_comp]
      rw [Polynomial.coeff_C_mul, one_mul, hSub, comp_C_mul_X_coeff] at h
      have hPow : (L : K) ^ (d - k) * (L : K) ^ k = (L : K) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hk.le]
      convert (ordinaryJet_natCast_integral (K := K) (L ^ (d - k))).mul h using 1
      rw [Nat.cast_pow, ← hPow]
      ring
    have hCoeff :
        PowerSeries.coeff K m ((powerSeriesEulerDividedConnection G n * Z) i j) =
          (Z.map (PowerSeries.coeff K m) * aeval M P) i j :=
      congrArg (fun A : Matrix ι ι K => A i j) (coeff_eulerDividedConnection_mul_frame_falling_symbol G Z M hZ m n)
    rw [hCoeff, aeval_nilpotent_eq_sum M d hd, Matrix.mul_apply, Finset.mul_sum]
    apply IsIntegral.sum
    intro l _
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply IsIntegral.sum
    intro k hk
    have hk' : k < d := Finset.mem_range.mp hk
    have hMem : (M ^ k) l j ∈ S := Finset.mem_image.mpr
      ⟨(k, l, j), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
    convert ((hInput m hm i l).mul (hJet k hk')).mul (hM _ hMem) using 1
    push_cast
    ring

end EValuesFactorization
