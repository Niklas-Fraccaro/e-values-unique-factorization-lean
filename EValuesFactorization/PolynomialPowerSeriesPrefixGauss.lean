import EValuesFactorization.GaussRadiusGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-! Recovering a polynomial's Gauss bound from a finite product prefix. -/

noncomputable section

open Filter Polynomial
open scoped NNReal PowerSeries Topology

namespace EValuesFactorization

variable {K : Type*} [NormedField K]

private theorem gaussNNNorm_trunc_le (ρ : ℝ≥0) (f : K⟦X⟧) (n : ℕ) {C : ℝ≥0}
    (hC : ∀ i < n, ‖PowerSeries.coeff K i f‖₊ * ρ ^ i ≤ C) :
    gaussNNNorm ρ (PowerSeries.trunc n f) ≤ C := by
  apply Finset.sup_le
  intro i _
  rw [PowerSeries.coeff_trunc]
  split_ifs with hi
  · exact hC i hi
  · simp

private theorem gaussNNNorm_trunc_polynomial_le (ρ : ℝ≥0) (f : K[X]) (n : ℕ) :
    gaussNNNorm ρ (PowerSeries.trunc n (f : K⟦X⟧)) ≤ gaussNNNorm ρ f :=
  gaussNNNorm_trunc_le ρ _ n fun i _ => by simpa only [Polynomial.coeff_coe] using gaussNNNorm_coeff_le ρ f i

variable [IsUltrametricDist K]

private theorem gaussNNNorm_one_le_of_mul_prefix_lt {D : ℕ} (f : K[X]) (hD : f.natDegree ≤ D)
    (g : K⟦X⟧) (hg₀ : PowerSeries.constantCoeff K g = 1) {B C B' : ℝ≥0} (hB : 1 ≤ B) (hBB' : B < B')
    (hg : ∀ i ≤ 2 * D, ‖PowerSeries.coeff K i g‖₊ ≤ B)
    (hfg : ∀ i ≤ 2 * D, ‖PowerSeries.coeff K i ((f : K⟦X⟧) * g)‖₊ ≤ C) :
    gaussNNNorm 1 f ≤ C * B' := by
  let k := D + 1
  let m := 2 * D + 1
  let ρ := B' ^ (-(1 / (k : ℝ)))
  have hB' : 1 < B' := hB.trans_lt hBB'
  have hk : (0 : ℝ) < k := by dsimp [k]; positivity
  have hρ : 0 < ρ := NNReal.rpow_pos (zero_lt_one.trans hB')
  have hρ₁ : ρ ≤ 1 := NNReal.rpow_le_one_of_one_le_of_nonpos hB'.le
    (neg_nonpos.mpr (one_div_nonneg.mpr hk.le))
  have hρk : ρ ^ k = B'⁻¹ := by
    change (B' ^ (-(1 / (k : ℝ)))) ^ k = _
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, show -(1 / (k : ℝ)) * k = -1 by field_simp [hk.ne'],
      NNReal.rpow_neg_one]
  let gHead := PowerSeries.trunc k g
  let gRest := g - (gHead : K⟦X⟧)
  let gTail := PowerSeries.trunc m gRest
  let p := PowerSeries.trunc m ((f : K⟦X⟧) * g)
  let q := PowerSeries.trunc m ((f * gTail : K[X]) : K⟦X⟧)
  have hHead : 1 ≤ gaussNNNorm ρ gHead := by
    have h := gaussNNNorm_coeff_le ρ gHead 0
    have h0 : gHead.coeff 0 = 1 := by
      simp [gHead, k, PowerSeries.coeff_trunc, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg₀]
    simpa only [h0, nnnorm_one, pow_zero, mul_one] using h
  have hTail : gaussNNNorm ρ gTail ≤ B / B' := by
    apply gaussNNNorm_trunc_le
    intro i hi
    by_cases h : i < k
    · simp [gRest, gHead, PowerSeries.coeff_trunc, h]
    · have hρi : ρ ^ i ≤ B'⁻¹ :=
        (pow_le_pow_of_le_one (zero_le _) hρ₁ (le_of_not_gt h)).trans_eq hρk
      have hgi : PowerSeries.coeff K i gRest = PowerSeries.coeff K i g := by
        simp [gRest, gHead, PowerSeries.coeff_trunc, h]
      rw [hgi, div_eq_mul_inv]
      exact mul_le_mul' (hg i (Nat.le_of_lt_succ hi)) hρi
  have hP : gaussNNNorm ρ p ≤ C := by
    apply gaussNNNorm_trunc_le
    intro i hi
    exact (mul_le_of_le_one_right (zero_le _) (pow_le_one₀ (zero_le _) hρ₁)).trans
      (hfg i (Nat.le_of_lt_succ hi))
  have hQ : gaussNNNorm ρ q ≤ gaussNNNorm ρ f * (B / B') :=
    (gaussNNNorm_trunc_polynomial_le ρ (f * gTail) m).trans
      ((gaussNNNorm_mul hρ _ _).le.trans (mul_le_mul_left' hTail _))
  have hSplit : p = f * gHead + q := by
    have hDeg : (f * gHead).natDegree < m :=
      (natDegree_mul_le.trans_lt (by
        have hHeadDeg := PowerSeries.natDegree_trunc_lt g D
        dsimp only [gHead, k, m] at *
        omega))
    calc
      p = PowerSeries.trunc m ((f : K⟦X⟧) * (↑gHead + gRest)) := by
        rw [show (↑gHead : K⟦X⟧) + gRest = g by simp [gRest]]
      _ = f * gHead + PowerSeries.trunc m ((f : K⟦X⟧) * gRest) := by
        rw [mul_add, PowerSeries.trunc_add, ← Polynomial.coe_mul, PowerSeries.trunc_coe_eq_self hDeg]
      _ = f * gHead + q := by
        rw [← PowerSeries.trunc_mul_trunc (n := m) (f : K⟦X⟧) gRest]
        simp only [q, Polynomial.coe_mul, gTail]
  have hAtρ : gaussNNNorm ρ f ≤ C := by
    by_contra! hC
    have hQ' : gaussNNNorm ρ q < gaussNNNorm ρ f := hQ.trans_lt
      (mul_lt_of_lt_one_right ((zero_le C).trans_lt hC) ((div_lt_one (zero_lt_one.trans hB')).mpr hBB'))
    have hSum := gaussNNNorm_add_le_max ρ p (-q)
    have hSubtract : p + (-q) = f * gHead := by rw [hSplit, add_neg_cancel_right]
    rw [hSubtract, gaussNNNorm_neg, gaussNNNorm_mul hρ] at hSum
    have hH : gaussNNNorm ρ f ≤ gaussNNNorm ρ f * gaussNNNorm ρ gHead :=
      le_mul_of_one_le_right (zero_le _) hHead
    exact (not_lt_of_ge (hH.trans hSum)) (max_lt ((hP.trans_lt hC)) hQ')
  have hWeight : (1 / ρ) ^ f.natDegree ≤ B' := by
    rw [one_div, inv_pow, ← inv_inv B', ← hρk]
    exact (inv_le_inv₀ (pow_pos hρ _) (pow_pos hρ k)).mpr
      (pow_le_pow_of_le_one (zero_le _) hρ₁ (by dsimp [k]; omega))
  exact (gaussNNNorm_radius_le_degree hρ hρ₁ f).trans (mul_le_mul' hAtρ hWeight)

/-- A degree-`D` polynomial has unit Gauss norm at most `B*C` if its
product with a series of constant term one has coefficients bounded by `C`
through degree `2D`, and the same prefix of the series is bounded by `B`. -/
theorem gaussNNNorm_one_le_of_powerSeries_mul_prefix {D : ℕ} (f : K[X]) (hD : f.natDegree ≤ D)
    (g : K⟦X⟧) (hg₀ : PowerSeries.constantCoeff K g = 1) {B C : ℝ≥0} (hB : 1 ≤ B)
    (hg : ∀ i ≤ 2 * D, ‖PowerSeries.coeff K i g‖₊ ≤ B)
    (hfg : ∀ i ≤ 2 * D, ‖PowerSeries.coeff K i ((f : K⟦X⟧) * g)‖₊ ≤ C) :
    gaussNNNorm 1 f ≤ C * B := by
  have hCont : Tendsto (fun b : ℝ≥0 => C * b) (𝓝[Set.Ioi B] B) (𝓝 (C * B)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hCont
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact gaussNNNorm_one_le_of_mul_prefix_lt f hD g hg₀ hB hb hg hfg

private theorem norm_coeff_prod_prefix {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧)
    (N : ℕ) {H : ℝ} (hH : 0 ≤ H) (hF : ∀ i ∈ s, ∀ n ≤ N, ‖PowerSeries.coeff K n (f i)‖ ≤ H) :
    ∀ n ≤ N, ‖PowerSeries.coeff K n (∏ i ∈ s, f i)‖ ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n _
    by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_one]
  | insert i s hi ih =>
    intro n hn
    rw [Finset.prod_insert hi, Finset.card_insert_of_not_mem hi, pow_succ', PowerSeries.coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro ab hab
    have habEq := Finset.mem_antidiagonal.mp hab
    have hab₁ : ab.1 ≤ N := by omega
    have hab₂ : ab.2 ≤ N := by omega
    rw [norm_mul]
    exact mul_le_mul (hF i (Finset.mem_insert_self _ _) _ hab₁)
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)) _ hab₂) (norm_nonneg _) hH

private theorem nnnorm_coeff_det_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι K⟦X⟧) (N : ℕ) {H : ℝ≥0}
    (hZ : ∀ n ≤ N, ∀ i j, ‖PowerSeries.coeff K n (Z i j)‖₊ ≤ H) :
    ∀ n ≤ N, ‖PowerSeries.coeff K n Z.det‖₊ ≤ H ^ Fintype.card ι := by
  intro n hn
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_pow, coe_nnnorm, Matrix.det_apply, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  change ‖PowerSeries.coeff K n ((Equiv.Perm.sign σ : ℤ) • ∏ i, Z (σ i) i)‖ ≤ _
  rw [map_zsmul, zsmul_eq_mul, norm_mul]
  have hProd := norm_coeff_prod_prefix Finset.univ (fun i => Z (σ i) i) N
    H.coe_nonneg (fun i _ m hm => NNReal.coe_le_coe.mpr (hZ m hm (σ i) i)) n hn
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)).trans
    (by simpa only [Finset.card_univ] using hProd)

/-- Bounded prefixes of a matrix frame and its left polynomial multiple
bound the polynomial matrix, with a fixed loss depending on its rank. -/
theorem gaussNNNorm_one_le_of_matrix_mul_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (Q : Matrix ι ι K[X]) (hQ : ∀ i j, (Q i j).natDegree ≤ D)
    (Z W : Matrix ι ι K⟦X⟧) (hMul : Polynomial.coeToPowerSeries.ringHom.mapMatrix Q * Z = W)
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1) {H : ℝ≥0} (hH : 1 ≤ H)
    (hZ : ∀ n ≤ 2 * D, ∀ i j, ‖PowerSeries.coeff K n (Z i j)‖₊ ≤ H)
    (hW : ∀ n ≤ 2 * D, ∀ i j, ‖PowerSeries.coeff K n (W i j)‖₊ ≤ H) :
    ∀ i j, gaussNNNorm 1 (Q i j) ≤ H ^ (2 * Fintype.card ι) := by
  intro i j
  have hDet₀ : PowerSeries.constantCoeff K Z.det = 1 := by
    rw [RingHom.map_det, hZ₀, Matrix.det_one]
  have hWrow : W i = ∑ l, ((Q i l : K⟦X⟧)) • Z l := by
    funext k
    rw [← hMul, Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply]
    rfl
  have hDetW : (Z.updateRow j (W i)).det = (Q i j : K⟦X⟧) * Z.det := by
    rw [hWrow, Matrix.det_updateRow_sum, smul_eq_mul]
  rw [two_mul, pow_add]
  apply gaussNNNorm_one_le_of_powerSeries_mul_prefix (Q i j) (hQ i j) Z.det hDet₀ (one_le_pow₀ hH)
    (nnnorm_coeff_det_prefix Z (2 * D) hZ)
  intro n hn
  rw [← hDetW]
  apply nnnorm_coeff_det_prefix _ (2 * D) _ n hn
  intro m hm a b
  by_cases ha : a = j
  · subst a
    simpa only [Matrix.updateRow_self] using hW m hm i b
  · simpa only [Matrix.updateRow_ne ha] using hZ m hm a b

end EValuesFactorization
