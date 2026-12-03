import EValuesFactorization.CompletedGaussDerivative
import EValuesFactorization.ConnectionBlockRadius
import EValuesFactorization.GenericTaylorPrefixNorm

/-! A finite divided-coefficient prefix bounds the radius of the actual generic matrix. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

private theorem coeff_of_derivative_intertwines {F V : Type*} [Field F] [CharZero F]
    (D : V → V) (S : V → F⟦X⟧) (c : V → F)
    (h0 : ∀ x, PowerSeries.constantCoeff F (S x) = c x)
    (hD : ∀ x, PowerSeries.derivative F (S x) = S (D x)) (n : ℕ) (x : V) :
    PowerSeries.coeff F n (S x) = c (D^[n] x) / (n.factorial : F) := by
  induction n generalizing x with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, Function.iterate_zero_apply,
      Nat.factorial_zero, Nat.cast_one, div_one] using h0 x
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff F n) (hD x)
    change PowerSeries.coeff F n (PowerSeries.derivative F (S x)) = PowerSeries.coeff F n (S (D x)) at h
    rw [PowerSeries.coeff_derivative, ih, ← Function.iterate_succ_apply] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((n : F) + 1), ← div_div]
    exact (eq_div_iff (by exact_mod_cast n.succ_ne_zero : (n : F) + 1 ≠ 0)).mpr h

private theorem le_matrixPowerSeriesRadius_of_connection_prefix
    {F L : Type*} [NormedField F] [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L]
    {d : ℕ} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (δ : F → F) (A : Matrix (Fin d) (Fin d) F) (τ : F →+* L⟦X⟧)
    (e : F →+* L) (he : ∀ a, ‖e a‖₊ = ‖a‖₊)
    (Y : Matrix (Fin d) (Fin d) L⟦X⟧)
    (hτ₀ : ∀ a, PowerSeries.constantCoeff L (τ a) = e a)
    (hτNorm : ∀ a n, ‖PowerSeries.coeff L n (τ a)‖ ≤ ‖a‖)
    (hτD : ∀ a, PowerSeries.derivative L (τ a) = τ (δ a))
    (hY₀ : (PowerSeries.constantCoeff L).mapMatrix Y = 1)
    (hY : formalMatrixDerivative Y = τ.mapMatrix A * Y)
    {N : ℕ} (hN : 0 < N) {H : ℝ≥0} (hH : 0 < H)
    (hPrefix : ∀ n ≤ N, ∀ i j, ‖PowerSeries.coeff L n (Y i j)‖₊ ≤ H) :
    (((padicFactorialRadius p * ((H * ‖(N.factorial : ℚ_[p])‖₊) ^
      (1 / (N : ℝ)))⁻¹) : ℝ≥0) : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y := by
  classical
  let V := Fin d → F
  have hYEntry (i j : Fin d) : PowerSeries.derivative L (Y i j) = ∑ l, τ (A i l) * Y l j := by
    exact congrArg (fun M : Matrix (Fin d) (Fin d) L⟦X⟧ => M i j) hY
  let D (x : V) (j : Fin d) : F := δ (x j) + ∑ i, x i * A i j
  let S (x : V) (j : Fin d) : L⟦X⟧ := ∑ i, τ (x i) * Y i j
  have hS₀ (x : V) (j : Fin d) : PowerSeries.constantCoeff L (S x j) = e (x j) := by
    have hEntry (i : Fin d) : PowerSeries.constantCoeff L (Y i j) = (1 : Matrix (Fin d) (Fin d) L) i j :=
      congrArg (fun M : Matrix (Fin d) (Fin d) L => M i j) hY₀
    simp only [S, map_sum, map_mul, hτ₀, hEntry, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp
  have hS (x : V) (j : Fin d) : PowerSeries.derivative L (S x j) = S (D x) j := by
    simp only [S, D, map_sum, Derivation.leibniz, smul_eq_mul, hτD, hYEntry, map_add,
      map_mul, Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [add_comm]
    congr 1 <;> first | (exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) | rw [Finset.sum_comm]
  have hCoeff (x : V) (j : Fin d) (n : ℕ) :
      PowerSeries.coeff L n (S x j) = e (D^[n] x j) / (n.factorial : L) :=
    coeff_of_derivative_intertwines D (fun x => S x j) (fun x => e (x j))
      (fun x => hS₀ x j) (fun x => hS x j) n x
  have hCoeffBound (x : V) (j : Fin d) : ‖PowerSeries.coeff L N (S x j)‖ ≤ (H : ℝ) * ‖x‖ := by
    simp only [S, map_sum, PowerSeries.coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro ab hab
    rw [norm_mul, mul_comm (‖PowerSeries.coeff L ab.1 (τ (x i))‖)]
    have hn : ab.2 ≤ N := by have := Finset.mem_antidiagonal.mp hab; omega
    exact mul_le_mul (NNReal.coe_le_coe.mpr (hPrefix _ hn i j))
      ((hτNorm (x i) _).trans (norm_le_pi_norm x i)) (norm_nonneg _) H.coe_nonneg
  have hFactorial : ‖(N.factorial : L)‖ = ‖(N.factorial : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
  have hB : 0 < H * ‖(N.factorial : ℚ_[p])‖₊ :=
    mul_pos hH (show 0 < ‖(N.factorial : ℚ_[p])‖ from
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
  have hD (x : V) : ‖D^[N] x‖₊ ≤ (H * ‖(N.factorial : ℚ_[p])‖₊) * ‖x‖₊ := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul, coe_nnnorm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have h := hCoeffBound x j
    have hNorm : ‖e (D^[N] x j)‖ = ‖D^[N] x j‖ := congrArg NNReal.toReal (he _)
    rw [hCoeff, norm_div, hNorm, hFactorial] at h
    have hNfact : 0 < ‖(N.factorial : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    exact ((div_le_iff₀ hNfact).mp h).trans_eq (mul_right_comm _ _ _)
  let R : ℝ≥0∞ := ((padicFactorialRadius p * ((H * ‖(N.factorial : ℚ_[p])‖₊) ^
    (1 / (N : ℝ)))⁻¹) : ℝ≥0)
  have hEntry (i j : Fin d) : R ≤ powerSeriesRadius (Y i j) := by
    let b : V := fun k => if k = i then 1 else 0
    have hb : S b j = Y i j := by
      simp [S, b, apply_ite τ]
    let c : V → L := fun x => e (x j)
    have hc (x : V) : ‖c x‖₊ ≤ ‖x‖₊ := by
      change ‖e (x j)‖₊ ≤ _
      rw [he]
      exact NNReal.coe_le_coe.mp (norm_le_pi_norm x j)
    rw [← hb]
    change R ≤ (FormalMultilinearSeries.ofScalars L (fun n => PowerSeries.coeff L n (S b j))).radius
    simp only [hCoeff]
    exact le_radius_dividedConnectionOrbit_of_block p D hN hB hD c hc b
  exact le_iInf fun i => le_iInf fun j => hEntry i j

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

private abbrev unitPos : (0 : ℝ≥0) < 1 := zero_lt_one

/-- A bound for the actual divided Taylor coefficients through positive
order `N` controls the entire capped radius. The explicit `N!` factor is
essential when summing the defects over finite places. -/
theorem le_gaussPointMatrixCappedRadius_of_prefix
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    {N : ℕ} (hN : 0 < N) {H : ℝ≥0} (hH : 0 < H)
    (hPrefix : ∀ n ≤ N, ∀ i j,
      ‖PowerSeries.coeff _ n (gaussPointFundamentalMatrix unitPos T U i j)‖₊ ≤ H) :
    min 1 (((padicFactorialRadius p * ((H * ‖(N.factorial : ℚ_[p])‖₊) ^
      (1 / (N : ℝ)))⁻¹) : ℝ≥0) : ℝ≥0∞) ≤ gaussPointMatrixCappedRadius T U 0 := by
  let F := GaussRationalField K unitPos
  let L := CompletedGaussField K unitPos
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  letI := completedGaussPadicNormedAlgebra (K := K) p unitPos
  let e : F →+* L := UniformSpace.Completion.coeRingHom
  let t := rationalTaylorAt unitPos (CompletedGaussField.isGaussPoint (K := K) unitPos)
  let τ : F →+* L⟦X⟧ := t
  let Y := gaussPointFundamentalMatrix unitPos T U
  let M := algebraMap K[X] (RatFunc K)
  let A : Matrix (Fin d) (Fin d) (RatFunc K) := fun i j => M (U i j) / M T
  let B : Matrix (Fin d) (Fin d) F := A
  let δ : F → F := gaussRationalDerivative unitPos
  have hMT : M T ≠ 0 := by
    simpa only [M, map_zero] using (RatFunc.algebraMap_injective K).ne hT
  have hClear (i j : Fin d) : M (U i j) = M T * A i j := by
    change _ = _ * (_ / _)
    rw [mul_comm (M T), div_mul_cancel₀ _ hMT]
  have hY₀ : (PowerSeries.constantCoeff L).mapMatrix Y = 1 := formalFundamentalMatrix_constantCoeff _
  have hY : formalMatrixDerivative Y = τ.mapMatrix B * Y :=
    gaussPointFundamentalMatrix_derivative_eq_rationalTaylor unitPos A T hT U hClear
  have hτ₀ (a : F) : PowerSeries.constantCoeff L (τ a) = e a :=
    constantCoeff_rationalTaylorAt_completedGauss unitPos a
  have he (a : F) : ‖e a‖₊ = ‖a‖₊ := UniformSpace.Completion.nnnorm_coe a
  have hτNorm (a : F) (n : ℕ) : ‖PowerSeries.coeff L n (τ a)‖ ≤ ‖a‖ := by
    have h : ‖PowerSeries.coeff L n (τ a)‖ ≤ ‖PowerSeries.constantCoeff L (τ a)‖ :=
      norm_coeff_rationalTaylorAt_le_constant (CompletedGaussField.isGaussPoint unitPos) (a : RatFunc K) n
    rw [hτ₀, show ‖e a‖ = ‖a‖ from congrArg NNReal.toReal (he a)] at h
    exact h
  have hτD (a : F) : PowerSeries.derivative L (τ a) = τ (δ a) :=
    derivative_rationalTaylorAt unitPos (CompletedGaussField.isGaussPoint unitPos) (a : RatFunc K)
  have h := le_matrixPowerSeriesRadius_of_connection_prefix p δ B τ e he Y hτ₀ hτNorm hτD hY₀ hY hN hH hPrefix
  have hUnit (ρ : ℝ≥0) (hρ : 0 < ρ) (hr : ρ = 1) :
      matrixPowerSeriesRadius (gaussPointFundamentalMatrix hρ T U) = matrixPowerSeriesRadius Y := by
    subst ρ
    rfl
  unfold gaussPointMatrixCappedRadius
  rw [show ENNReal.ofReal (Real.exp 0) = 1 by simp, hUnit _ _ (by simp)]
  exact min_le_min le_rfl h

end EValuesFactorization
