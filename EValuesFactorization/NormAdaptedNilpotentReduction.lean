import EValuesFactorization.BoundedPerturbedDerivative
import EValuesFactorization.MatrixDerivativeOperator
import EValuesFactorization.NormAdaptedEulerBasis

/-! Quantitative norm adjustment for a connection with nilpotent reduction. -/

noncomputable section

open Finset
open scoped Matrix NNReal

namespace EValuesFactorization

variable {K L ι : Type*} [CommRing K] [NontriviallyNormedField L] [IsUltrametricDist L]
  [Algebra K L] [Fintype ι] [DecidableEq ι]

omit [IsUltrametricDist L] [DecidableEq ι] in
private theorem derivation_mulVec (δ : Derivation K L L) (A : Matrix ι ι L) (x : ι → L) :
    (fun i => δ ((A *ᵥ x) i)) = A.map δ *ᵥ x + A *ᵥ fun i => δ (x i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, Pi.add_apply, Matrix.map_apply,
    Derivation.leibniz, smul_eq_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

set_option maxHeartbeats 1300000 in
/-- A nilpotent constant reduction bounds the orbit of each vector under
the differential operator. The only required norm bound on the scalar
derivation is contractivity. -/
theorem exists_normBound_matrixDerivativeOperator_iterate_of_nilpotent_reduction
    (δ : Derivation K L L) (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖) (G : Matrix ι ι L)
    (U : (Matrix ι ι L)ˣ) (M : Matrix ι ι L) (hM : M.map δ = 0)
    (hU : (U : Matrix ι ι L).map δ = G * (U : Matrix ι ι L) - (U : Matrix ι ι L) * M)
    {n : ℕ} (hNil : M ^ n = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l x, ‖x‖ ≤ 1 →
      ‖(matrixDerivativeOperator δ G : (ι → L) → (ι → L))^[l] x‖ ≤ B := by
  let V := ι → L
  letI : IsUltrametricDist V := isUltrametricDist_finite_pi
  let P : V →+ V := M.mulVecLin.toAddMonoidHom
  let d : V →+ V := {
    toFun := fun x i => δ (x i)
    map_zero' := funext fun _ => map_zero δ
    map_add' _ _ := funext fun _ => map_add δ _ _ }
  let J := d - P
  let D := matrixDerivativeOperator δ G
  let U₀ : Matrix ι ι L := U
  let Ui : Matrix ι ι L := ↑U⁻¹
  let T (A : Matrix ι ι L) : ℝ≥0 := max 1 ((univ : Finset (ι × ι)).sup fun ij => ‖A ij.1 ij.2‖₊)
  have hT (A : Matrix ι ι L) : (1 : ℝ) ≤ T A := by
    exact_mod_cast (show (1 : ℝ≥0) ≤ T A from le_max_left _ _)
  have hTNorm (A : Matrix ι ι L) (i j : ι) : ‖A i j‖ ≤ T A :=
    NNReal.coe_le_coe.mpr ((le_sup (f := fun ij : ι × ι => ‖A ij.1 ij.2‖₊) (mem_univ (i, j))).trans
      (le_max_right _ _))
  have hConj (x : V) : D (U₀ *ᵥ x) = U₀ *ᵥ J x := by
    change (fun i => δ ((U₀ *ᵥ x) i)) - G *ᵥ (U₀ *ᵥ x) = U₀ *ᵥ (d x - M *ᵥ x)
    rw [derivation_mulVec, hU, Matrix.sub_mulVec, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec]
    change (G * U₀) *ᵥ x - (U₀ * M) *ᵥ x + U₀ *ᵥ d x - (G * U₀) *ᵥ x = _
    abel
  have hIter (l : ℕ) (x : V) : (D : V → V)^[l] (U₀ *ᵥ x) = U₀ *ᵥ (J : V → V)^[l] x := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hConj]
  have hComm : Function.Commute d P := by
    intro x
    change (fun i => δ ((M *ᵥ x) i)) = M *ᵥ fun i => δ (x i)
    rw [derivation_mulVec, hM, Matrix.zero_mulVec, zero_add]
  have hd (x : V) : ‖d x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (hδ (x i)).trans (norm_le_pi_norm x i)
  have hP (x : V) : ‖P x‖ ≤ T M * ‖x‖ :=
    norm_mulVec_le_of_entry_norm_le M x (NNReal.coe_nonneg _) (hTNorm M)
  have hPow (l : ℕ) (x : V) : (P : V → V)^[l] x = M ^ l *ᵥ x := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact Matrix.mulVec_mulVec _ _ _
  let B : ℝ := T U₀ * ((T M : ℝ) ^ (n - 1) * (T Ui : ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, fun l x hx => ?_⟩
  have hJi (y : V) : ‖(J : V → V)^[l] y‖ ≤ (T M : ℝ) ^ (n - 1) * ‖y‖ :=
    norm_iterate_sub_le_of_nilpotent d P hComm hd (hT M) hP
      (fun z => by rw [hPow, hNil, Matrix.zero_mulVec]) l y
  let y := Ui *ᵥ x
  have hy : U₀ *ᵥ y = x := by
    change U₀ *ᵥ (Ui *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, show U₀ * Ui = 1 from U.mul_inv, Matrix.one_mulVec]
  have hBound : ‖y‖ ≤ T Ui :=
    (norm_mulVec_le_of_entry_norm_le Ui x (NNReal.coe_nonneg _) (hTNorm Ui)).trans
      (mul_le_of_le_one_right (NNReal.coe_nonneg _) hx)
  change ‖(D : V → V)^[l] x‖ ≤ B
  rw [← hy, hIter]
  exact (norm_mulVec_le_of_entry_norm_le U₀ _ (NNReal.coe_nonneg _) (hTNorm U₀)).trans
    (mul_le_mul_of_nonneg_left ((hJi y).trans
      (mul_le_mul_of_nonneg_left hBound (pow_nonneg (NNReal.coe_nonneg _) _))) (NNReal.coe_nonneg _))

/-- In the nilpotent reduction case, an adapted meromorphic basis changes
the connection to entrywise norm at most one with explicit gauge cost. -/
theorem exists_normAdaptedGauge_of_nilpotent_reduction
    [IsDiscreteValuationRing (normUnitBall L)] [Nonempty ι]
    (δ : Derivation K L L) (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖) (G : Matrix ι ι L)
    (U : (Matrix ι ι L)ˣ) (M : Matrix ι ι L) (hM : M.map δ = 0)
    (hU : (U : Matrix ι ι L).map δ = G * (U : Matrix ι ι L) - (U : Matrix ι ι L) * M)
    {n : ℕ} (hNil : M ^ n = 0) {C : ℝ} (hC : 1 ≤ C) (hG : ∀ i j, ‖G i j‖ ≤ C) :
    ∃ (X : (Matrix ι ι L)ˣ) (A : Matrix ι ι L),
      (X : Matrix ι ι L).map δ + (X : Matrix ι ι L) * A = G * (X : Matrix ι ι L) ∧
      (∀ i j, ‖(X : Matrix ι ι L) i j‖ ≤ C ^ (Fintype.card ι - 1)) ∧
      (∀ i j, ‖(↑X⁻¹ : Matrix ι ι L) i j‖ ≤ 1) ∧
      ∀ i j, ‖A i j‖ ≤ 1 := by
  obtain ⟨B, hB, hBound⟩ :=
    exists_normBound_matrixDerivativeOperator_iterate_of_nilpotent_reduction δ hδ G U M hM hU hNil
  obtain ⟨X, hX, hXi, hIntegral⟩ := exists_normAdaptedGauge_of_bounded_powers δ
    (matrixDerivativeOperator δ G) hδ (matrixDerivativeOperator_smul δ G) hB hC
    (norm_matrixDerivativeOperator_le δ hδ G hC hG) hBound
  let Y : Matrix ι ι L := X
  let W : Matrix ι ι L := ↑X⁻¹
  let A := W * (G * Y - Y.map δ)
  have hEq : Y.map δ + Y * A = G * Y := by
    change Y.map δ + Y * (W * (G * Y - Y.map δ)) = G * Y
    rw [← mul_assoc, show Y * W = 1 from X.mul_inv, one_mul]
    abel
  refine ⟨X, A, hEq, hX, hXi, fun i j => ?_⟩
  have hCol : matrixDerivativeOperator δ G (fun k => Y k j) =
      fun k => -((G * Y - Y.map δ) k j) := by
    funext k
    change δ (Y k j) - (G * Y) k j = -((G * Y - Y.map δ) k j)
    rw [Matrix.sub_apply, Matrix.map_apply, neg_sub]
  have h := hIntegral i j
  change ‖(W *ᵥ matrixDerivativeOperator δ G (fun k => Y k j)) i‖ ≤ 1 at h
  rw [hCol] at h
  change ‖∑ k, W i k * -((G * Y - Y.map δ) k j)‖ ≤ 1 at h
  simpa only [mul_neg, sum_neg_distrib, norm_neg, Matrix.mul_apply, A] using h

end EValuesFactorization
