import EValuesFactorization.BoundedPerturbedDerivative
import EValuesFactorization.DerivativeLatticeSpan
import EValuesFactorization.TateDiskEulerUnit
import Stage15DeterminantNonvanishing

/-! Bounded iterates of the Euler connection on a Tate disk on which
the normalized analytic fundamental matrix is invertible. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries Matrix

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {s : ℝ≥0} [Fact (0 < s)]

omit [CompleteSpace K] in
/-- Euler differentiation on a fixed closed disk has operator norm at most one. -/
theorem norm_euler_le (x : TateDisk K s) : ‖euler x‖ ≤ ‖x‖ := by
  change ‖coordinate s * derivative x‖ ≤ ‖x‖
  rw [TateDisk.norm_mul, norm_coordinate, mul_comm]
  exact norm_derivative_mul_le x

private def eulerAddHom : TateDisk K s →+ TateDisk K s where
  toFun := euler
  map_zero' := by
    apply taylor_injective s
    simp [taylor_euler, powerSeriesEuler]
  map_add' a b := by
    apply taylor_injective s
    simp [taylor_euler, powerSeriesEuler, mul_add]

private theorem euler_mul (a b : TateDisk K s) :
    euler (a * b) = euler a * b + a * euler b := by
  apply taylor_injective s
  simp only [taylor_euler, map_mul, map_add, powerSeriesEuler, Derivation.leibniz, smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem euler_mulVec (A : Matrix ι ι (TateDisk K s)) (x : ι → TateDisk K s) :
    (fun i => euler ((A *ᵥ x) i)) =
      (A.map euler) *ᵥ x + A *ᵥ (fun i => euler (x i)) := by
  funext i
  change eulerAddHom (∑ j, A i j * x j) =
    (∑ j, euler (A i j) * x j) + ∑ j, A i j * euler (x j)
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact euler_mul _ _

omit [CompleteSpace K] [DecidableEq ι] in
private theorem norm_mulVec_le_of_entries_le (A : Matrix ι ι (TateDisk K s)) (x : ι → TateDisk K s)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) : ‖A *ᵥ x‖ ≤ C * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  change ‖∑ j, A i j * x j‖ ≤ C * ‖x‖
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC (norm_nonneg _))
  intro j _
  rw [TateDisk.norm_mul]
  exact mul_le_mul (hA i j) (norm_le_pi_norm x j) (norm_nonneg _) hC

/-- The Euler connection operator acting on columns. -/
def eulerConnectionOperator (N : Matrix ι ι (TateDisk K s)) (x : ι → TateDisk K s) :
    ι → TateDisk K s :=
  (fun i => euler (x i)) - N *ᵥ x

set_option maxHeartbeats 850000 in
/-- An invertible analytic reduction to a nilpotent constant residue gives
a uniform bound on all Euler-connection iterates. -/
theorem norm_iterate_eulerConnectionOperator_le_of_nilpotent_reduction
    (N : Matrix ι ι (TateDisk K s)) (Y : (Matrix ι ι (TateDisk K s))ˣ) (M : Matrix ι ι K)
    (hY : (Y : Matrix ι ι (TateDisk K s)).map euler = N * (Y : Matrix ι ι (TateDisk K s)) -
      (Y : Matrix ι ι (TateDisk K s)) * (algebraMap K (TateDisk K s)).mapMatrix M)
    {d : ℕ} (hNil : M ^ d = 0)
    {B C T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hYNorm : ∀ i j, ‖(Y : Matrix ι ι (TateDisk K s)) i j‖ ≤ B)
    (hInvNorm : ∀ i j, ‖(↑Y⁻¹ : Matrix ι ι (TateDisk K s)) i j‖ ≤ C)
    (hMNorm : ∀ i j, ‖M i j‖ ≤ T) (n : ℕ) (x : ι → TateDisk K s) :
    ‖(eulerConnectionOperator N)^[n] x‖ ≤ (B * (T ^ (d - 1) * C)) * ‖x‖ := by
  let V := ι → TateDisk K s
  letI : IsUltrametricDist V := isUltrametricDist_finite_pi
  let Y₀ := (Y : Matrix ι ι (TateDisk K s))
  let A := (algebraMap K (TateDisk K s)).mapMatrix M
  let D := eulerConnectionOperator N
  let δ : V →+ V :=
    { toFun := fun v i => eulerAddHom (v i)
      map_zero' := funext fun _ => map_zero eulerAddHom
      map_add' := fun v w => funext fun i => map_add eulerAddHom (v i) (w i) }
  let P : V →+ V := A.mulVecLin.toAddMonoidHom
  let J := δ - P
  have hReduce (w : V) : D (Y₀ *ᵥ w) = Y₀ *ᵥ J w := by
    change (fun i => euler ((Y₀ *ᵥ w) i)) - N *ᵥ (Y₀ *ᵥ w) = Y₀ *ᵥ (δ w - A *ᵥ w)
    rw [euler_mulVec, hY, Matrix.sub_mulVec, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec]
    change (N * Y₀) *ᵥ w - (Y₀ * A) *ᵥ w + Y₀ *ᵥ δ w - (N * Y₀) *ᵥ w = _
    abel
  have hIter (m : ℕ) (w : V) : D^[m] (Y₀ *ᵥ w) = Y₀ *ᵥ (J : V → V)^[m] w := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hReduce]
  have hConst : A.map euler = 0 := by
    ext i j : 1
    apply taylor_injective s
    change taylor s (euler (algebraMap K (TateDisk K s) (M i j))) = taylor s 0
    rw [taylor_euler, taylor_algebraMap, map_zero]
    simp [powerSeriesEuler]
  have hComm : Function.Commute δ P := by
    intro w
    change (fun i => euler ((A *ᵥ w) i)) = A *ᵥ (fun i => euler (w i))
    rw [euler_mulVec, hConst, Matrix.zero_mulVec, zero_add]
  have hδ (w : V) : ‖δ w‖ ≤ ‖w‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (norm_euler_le (w i)).trans (norm_le_pi_norm w i)
  have hP (w : V) : ‖P w‖ ≤ T * ‖w‖ :=
    norm_mulVec_le_of_entries_le A w (zero_le_one.trans hT) fun i j => by
      change ‖algebraMap K (TateDisk K s) (M i j)‖ ≤ T
      rw [norm_algebraMap']
      exact hMNorm i j
  have hAPow : A ^ d = 0 := by
    change ((algebraMap K (TateDisk K s)).mapMatrix M) ^ d = 0
    rw [← map_pow, hNil, map_zero]
  have hPPow (m : ℕ) (w : V) : (P : V → V)^[m] w = A ^ m *ᵥ w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact Matrix.mulVec_mulVec _ _ _
  have hBound (w : V) : ‖(J : V → V)^[n] w‖ ≤ T ^ (d - 1) * ‖w‖ :=
    norm_iterate_sub_le_of_nilpotent δ P hComm hδ hT hP
      (fun z => by rw [hPPow, hAPow, Matrix.zero_mulVec]) n w
  let w := (↑Y⁻¹ : Matrix ι ι (TateDisk K s)) *ᵥ x
  have hW : Y₀ *ᵥ w = x := by
    change Y₀ *ᵥ ((↑Y⁻¹ : Matrix ι ι (TateDisk K s)) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, show Y₀ * (↑Y⁻¹ : Matrix ι ι (TateDisk K s)) = 1 from Y.mul_inv,
      Matrix.one_mulVec]
  change ‖D^[n] x‖ ≤ _
  calc
    _ = ‖Y₀ *ᵥ (J : V → V)^[n] w‖ := by rw [← hIter, hW]
    _ ≤ B * ‖(J : V → V)^[n] w‖ := norm_mulVec_le_of_entries_le _ _ hB hYNorm
    _ ≤ B * (T ^ (d - 1) * ‖w‖) := mul_le_mul_of_nonneg_left (hBound w) hB
    _ ≤ B * (T ^ (d - 1) * (C * ‖x‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_mulVec_le_of_entries_le _ _ hC hInvNorm)
        (pow_nonneg (zero_le_one.trans hT) _)) hB
    _ = _ := by ring

/-- An analytic horizontal basis bounds all powers of the Euler connection
by the product of the bounds for that basis and its inverse. -/
theorem norm_iterate_eulerConnectionOperator_le_of_trivialization
    (N : Matrix ι ι (TateDisk K s)) (Y : (Matrix ι ι (TateDisk K s))ˣ)
    (hY : (Y : Matrix ι ι (TateDisk K s)).map euler = N * (Y : Matrix ι ι (TateDisk K s)))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hYNorm : ∀ i j, ‖(Y : Matrix ι ι (TateDisk K s)) i j‖ ≤ B)
    (hInvNorm : ∀ i j, ‖(↑Y⁻¹ : Matrix ι ι (TateDisk K s)) i j‖ ≤ C)
    (n : ℕ) (x : ι → TateDisk K s) :
    ‖(eulerConnectionOperator N)^[n] x‖ ≤ (B * C) * ‖x‖ := by
  simpa only [one_pow, one_mul] using norm_iterate_eulerConnectionOperator_le_of_nilpotent_reduction
    N Y 0 (by simpa only [map_zero, mul_zero, sub_zero] using hY)
    (d := 1) (by rw [pow_one]) hB hC (T := 1) le_rfl hYNorm hInvNorm (by simp) n x

/-- A normalized formal regular-singular reduction and its Euler connection
lift to an analytic invertible reduction strictly inside their common radius. -/
theorem exists_eulerReduction_of_lt_radius [CharZero K]
    (N Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (h0 : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = N * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hNrad : (s : ℝ≥0∞) < matrixPowerSeriesRadius N)
    (hYrad : (s : ℝ≥0∞) < matrixPowerSeriesRadius Y) :
    ∃ (A : Matrix ι ι (TateDisk K s)) (U : (Matrix ι ι (TateDisk K s))ˣ),
      (taylor s).mapMatrix A = N ∧ (taylor s).mapMatrix (U : Matrix ι ι (TateDisk K s)) = Y ∧
      (U : Matrix ι ι (TateDisk K s)).map euler =
        A * (U : Matrix ι ι (TateDisk K s)) -
          (U : Matrix ι ι (TateDisk K s)) * (algebraMap K (TateDisk K s)).mapMatrix M := by
  choose an hAn using fun i j =>
    exists_taylor_eq_of_lt_powerSeriesRadius (N i j) (hNrad.trans_le (matrixPowerSeriesRadius_le_entry N i j))
  choose yn hYn using fun i j =>
    exists_taylor_eq_of_lt_powerSeriesRadius (Y i j) (hYrad.trans_le (matrixPowerSeriesRadius_le_entry Y i j))
  let A : Matrix ι ι (TateDisk K s) := an
  let V : Matrix ι ι (TateDisk K s) := yn
  let C := (algebraMap K (TateDisk K s)).mapMatrix M
  have hA : (taylor s).mapMatrix A = N := Matrix.ext hAn
  have hV : (taylor s).mapMatrix V = Y := Matrix.ext hYn
  have hC : (taylor s).mapMatrix C = (PowerSeries.C K).mapMatrix M :=
    Matrix.ext fun i j => taylor_algebraMap s (M i j)
  have hDeriv : V.map euler = A * V - V * C := by
    ext i j : 1
    apply taylor_injective s
    have h := congrArg (fun M : Matrix ι ι K⟦X⟧ => M i j) hY
    rw [show taylor s ((V.map euler) i j) = powerSeriesEuler (Y i j) by
          rw [Matrix.map_apply, taylor_euler, hYn]]
    change powerSeriesEuler (Y i j) = ((taylor s).mapMatrix (A * V - V * C)) i j
    rw [map_sub, map_mul, map_mul, hA, hV, hC]
    exact h
  have hDet0 : evalAtZero s V.det = 1 := by
    rw [← constantCoeff_taylor, RingHom.map_det, hV, RingHom.map_det, h0, Matrix.det_one]
  have hDet : euler V.det = (A.trace - C.trace) * V.det := by
    apply taylor_injective s
    rw [taylor_euler, map_mul, map_sub, RingHom.map_det, hV]
    have hTra : taylor s A.trace = N.trace := by
      unfold Matrix.trace
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hAn i i
    have hTrC : taylor s C.trace = ((PowerSeries.C K).mapMatrix M).trace := by
      unfold Matrix.trace
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => taylor_algebraMap s (M i i)
    rw [hTra, hTrC]
    exact StrictEUnit.scaled_derivation_det_two_sided (PowerSeries.derivative K) PowerSeries.X
      N ((PowerSeries.C K).mapMatrix M) Y (fun i j => congrArg (fun Q : Matrix ι ι K⟦X⟧ => Q i j) hY)
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr
    (isUnit_of_euler_eq_mul (hDet0.trans_ne one_ne_zero) (A.trace - C.trace) hDet)
  exact ⟨A, U, hA, hU.symm ▸ hV, hU.symm ▸ hDeriv⟩

/-- A normalized formal fundamental matrix and its Euler connection lift
to an analytic horizontal basis strictly inside their common radius. -/
theorem exists_eulerTrivialization_of_lt_radius [CharZero K]
    (N Y : Matrix ι ι K⟦X⟧) (h0 : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = N * Y)
    (hNrad : (s : ℝ≥0∞) < matrixPowerSeriesRadius N)
    (hYrad : (s : ℝ≥0∞) < matrixPowerSeriesRadius Y) :
    ∃ (A : Matrix ι ι (TateDisk K s)) (U : (Matrix ι ι (TateDisk K s))ˣ),
      (taylor s).mapMatrix A = N ∧ (taylor s).mapMatrix (U : Matrix ι ι (TateDisk K s)) = Y ∧
      (U : Matrix ι ι (TateDisk K s)).map euler = A * (U : Matrix ι ι (TateDisk K s)) := by
  obtain ⟨A, U, hA, hU, hEq⟩ := exists_eulerReduction_of_lt_radius N Y 0 h0
    (by simpa only [map_zero, mul_zero, sub_zero] using hY) hNrad hYrad
  exact ⟨A, U, hA, hU, by simpa only [map_zero, mul_zero, sub_zero] using hEq⟩

end EValuesFactorization.TateDisk
