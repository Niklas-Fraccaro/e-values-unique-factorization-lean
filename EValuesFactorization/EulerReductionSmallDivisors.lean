import EValuesFactorization.ChristolFallingCoefficients
import EValuesFactorization.MatrixSplitAnnihilator
import EValuesFactorization.PadicDivisorRecurrence
import EValuesFactorization.TateDiskTaylor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The normalized Euler coefficient recurrence and its adjugate small divisors. -/

noncomputable section

open Finset Polynomial StrictEUnit IsUltrametricDist
open scoped PowerSeries NNReal ENNReal Matrix

namespace EValuesFactorization

variable {K J : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype J] [DecidableEq J]

/-- The matrix of the commutator with (M), in the matrix-unit basis. -/
def eulerCommutatorMatrix {K : Type*} [Field K] (M : Matrix J J K) : Matrix (J × J) (J × J) K :=
  Matrix.of fun i j =>
    (if i.2 = j.2 then M i.1 j.1 else 0) - (if i.1 = j.1 then M j.2 i.2 else 0)

theorem eulerCommutatorMatrix_mulVec {K : Type*} [Field K] (M V : Matrix J J K) (i : J × J) :
    (eulerCommutatorMatrix M *ᵥ fun j : J × J => V j.1 j.2) i =
      (M * V) i.1 i.2 - (V * M) i.1 i.2 := by
  simp only [Matrix.mulVec, dotProduct, eulerCommutatorMatrix, Matrix.of_apply, sub_mul,
    sum_sub_distrib, Matrix.mul_apply]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp [ite_mul, eq_comm]
  · rw [Fintype.sum_prod_type_right]
    simp [ite_mul, eq_comm, mul_comm]

omit [IsUltrametricDist K] [DecidableEq J] in
private theorem coeff_mul_matrix (n : ℕ) (A B : Matrix J J K⟦X⟧) (i j : J) :
    PowerSeries.coeff K n ((A * B) i j) =
      ∑ m ∈ antidiagonal n, ((A.map (PowerSeries.coeff K m.1)) *
        (B.map (PowerSeries.coeff K m.2))) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, PowerSeries.coeff_mul]
  exact sum_comm

omit [IsUltrametricDist K] in
private theorem coeff_mul_matrix_C (n : ℕ) (A : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (i j : J) :
    PowerSeries.coeff K n ((A * (PowerSeries.C K).mapMatrix M) i j) =
      (A.map (PowerSeries.coeff K n) * M) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply, RingHom.mapMatrix_apply, map_sum,
    PowerSeries.coeff_mul_C]

omit [IsUltrametricDist K] in
theorem eulerReduction_residue_eq_constant (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1) :
    G.map (PowerSeries.coeff K 0) = M := by
  ext l j : 1
  have h := congrArg (fun Z : Matrix J J K⟦X⟧ => PowerSeries.coeff K 0 (Z l j)) hY
  simp only [Matrix.map_apply, coeff_powerSeriesEuler, Nat.cast_zero, zero_mul, Matrix.sub_apply,
    map_sub] at h
  rw [coeff_mul_matrix_C, coeff_mul_matrix, antidiagonal_zero, sum_singleton,
    hY₀, Matrix.mul_one, Matrix.one_mul] at h
  exact sub_eq_zero.mp h.symm

omit [IsUltrametricDist K] in
/-- At any positive index, the coefficient equation is a shifted commutator
applied to the unknown coefficient, with forcing from the lower coefficients. -/
theorem eulerReduction_coeff_recurrence (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1) (n : ℕ) (i : J × J) :
    let m := n + 1
    let A := Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M
    let V := fun j : J × J => PowerSeries.coeff K m (Y j.1 j.2)
    (A *ᵥ V) i = ∑ u ∈ (antidiagonal m).erase (0, m),
      (G.map (PowerSeries.coeff K u.1) * Y.map (PowerSeries.coeff K u.2)) i.1 i.2 := by
  have hM := eulerReduction_residue_eq_constant G Y M hY hY₀
  let m := n + 1
  let t := antidiagonal m
  let F (u : ℕ × ℕ) :=
    (G.map (PowerSeries.coeff K u.1) * Y.map (PowerSeries.coeff K u.2)) i.1 i.2
  have hMem : (0, m) ∈ t := mem_antidiagonal.mpr (zero_add _)
  have h := congrArg (fun Z : Matrix J J K⟦X⟧ => PowerSeries.coeff K m (Z i.1 i.2)) hY
  simp only [Matrix.map_apply, coeff_powerSeriesEuler, Matrix.sub_apply, map_sub] at h
  rw [coeff_mul_matrix_C, coeff_mul_matrix] at h
  change (m : K) * PowerSeries.coeff K m (Y i.1 i.2) =
    (∑ u ∈ t, F u) - (Y.map (PowerSeries.coeff K m) * M) i.1 i.2 at h
  rw [← sum_erase_add t F hMem] at h
  have hF : F (0, m) = (M * Y.map (PowerSeries.coeff K m)) i.1 i.2 := by
    simp only [F, hM]
  rw [hF] at h
  change ((Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M) *ᵥ
    fun j : J × J => PowerSeries.coeff K m (Y j.1 j.2)) i = ∑ u ∈ t.erase (0, m), F u
  rw [Matrix.sub_mulVec, Pi.sub_apply]
  change ((Matrix.diagonal (fun _ : J × J => (m : K))) *ᵥ
      fun j : J × J => PowerSeries.coeff K m (Y j.1 j.2)) i - _ = _
  rw [Matrix.diagonal_const_mulVec]
  change (m : K) * PowerSeries.coeff K m (Y i.1 i.2) -
      (eulerCommutatorMatrix M *ᵥ fun j : J × J => (Y.map (PowerSeries.coeff K m)) j.1 j.2) i = _
  rw [eulerCommutatorMatrix_mulVec]
  linear_combination h

private theorem adjugate_norm_le_pow {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (C : ℝ≥0) (hA : ∀ i j, ‖A i j‖ ≤ C) (i j : I) :
    ‖A.adjugate i j‖ ≤ (C : ℝ) ^ (Fintype.card I - 1) := by
  rw [Matrix.adjugate_apply]
  rw [Matrix.det_apply']
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  rw [norm_mul, norm_prod]
  have hs : ‖(↑↑(Equiv.Perm.sign σ) : K)‖ ≤ 1 := norm_intCast_le_one K _
  let k := σ.symm j
  let f (l : I) : ℝ := ‖A.updateRow j (Pi.single i 1) (σ l) l‖
  have hk : σ k = j := σ.apply_symm_apply j
  have hf (l : I) : 0 ≤ f l := norm_nonneg _
  have hkBound : f k ≤ 1 := by
    change ‖A.updateRow j (Pi.single i 1) (σ k) k‖ ≤ 1
    rw [hk]
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  have hOther (l : I) (hl : l ∈ (univ : Finset I).erase k) : f l ≤ C := by
    have hNe : σ l ≠ j := fun he => (ne_of_mem_erase hl) (σ.injective (he.trans hk.symm))
    change ‖A.updateRow j (Pi.single i 1) (σ l) l‖ ≤ C
    rw [Matrix.updateRow_ne hNe]
    exact hA _ _
  calc
    ‖(↑↑(Equiv.Perm.sign σ) : K)‖ * (∏ l, f l) ≤ ∏ l, f l :=
      mul_le_of_le_one_left (prod_nonneg fun l _ => hf l) hs
    _ = f k * ∏ l ∈ (univ : Finset I).erase k, f l :=
      (mul_prod_erase univ f (mem_univ k)).symm
    _ ≤ 1 * ∏ _l ∈ (univ : Finset I).erase k, (C : ℝ) :=
      mul_le_mul hkBound (prod_le_prod (fun l _ => hf l) hOther)
        (prod_nonneg fun l _ => hf l) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_erase_of_mem (mem_univ k), card_univ]

private theorem coeff_bound_of_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (C : ℝ≥0) (hA : ∀ i j, ‖A i j‖ ≤ C) (hDet : A.det ≠ 0)
    (v : I → K) (c : ℝ) (hc : 0 ≤ c) (hv : ∀ i, ‖(A *ᵥ v) i‖ ≤ c) (i : I) :
    ‖v i‖ ≤ ‖A.det‖⁻¹ * ((C : ℝ) ^ (Fintype.card I - 1) * c) := by
  have hEq : A.adjugate *ᵥ (A *ᵥ v) = A.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  have hBound : ‖(A.adjugate *ᵥ (A *ᵥ v)) i‖ ≤ (C : ℝ) ^ (Fintype.card I - 1) * c := by
    change ‖∑ j, A.adjugate i j * (A *ᵥ v) j‖ ≤ _
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j _
    rw [norm_mul]
    exact mul_le_mul (adjugate_norm_le_pow A C hA _ _) (hv j) (norm_nonneg _) (by positivity)
  rw [hEq, Pi.smul_apply, smul_eq_mul, norm_mul] at hBound
  rw [inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr hDet), mul_comm]
  exact hBound

set_option maxHeartbeats 850000 in
/-- Unit shifted commutator determinants propagate integrality through a
finite prefix of a normalized Euler reduction. A finite initial segment
can include all resonant indices. -/
theorem norm_eulerReduction_coeff_le_one_of_unit_det
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1)
    (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ 1) (N n : ℕ)
    (hInitial : ∀ m ≤ N, ∀ i j, ‖PowerSeries.coeff K m (Y i j)‖ ≤ 1)
    (hDet : ∀ m, N < m → m ≤ n →
      ‖(Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M).det‖ = 1) :
    ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m (Y i j)‖ ≤ 1 := by
  have hM (i j : J) : ‖M i j‖ ≤ 1 := by
    rw [← eulerReduction_residue_eq_constant G Y M hY hY₀]
    exact hG 0 i j
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm i j
    by_cases h : m ≤ N
    · exact hInitial m h i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let A := Matrix.scalar (J × J) ((k + 1 : ℕ) : K) - eulerCommutatorMatrix M
    let v (i : J × J) := PowerSeries.coeff K (k + 1) (Y i.1 i.2)
    have hA (i j : J × J) : ‖A i j‖ ≤ 1 := by
      change ‖(Matrix.scalar (J × J) ((k + 1 : ℕ) : K)) i j - (eulerCommutatorMatrix M) i j‖ ≤ 1
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs
        · exact norm_natCast_le_one _ _
        · simp
      · rw [norm_neg]
        simp only [eulerCommutatorMatrix, Matrix.of_apply, sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · split_ifs
          · exact hM _ _
          · simp
        · rw [norm_neg]
          split_ifs
          · exact hM _ _
          · simp
    have hForce (i : J × J) : ‖(A *ᵥ v) i‖ ≤ 1 := by
      rw [eulerReduction_coeff_recurrence G Y M hY hY₀ k i]
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro u hu
      have hTotal := mem_antidiagonal.mp (mem_of_mem_erase hu)
      have hPos : 0 < u.1 := by
        by_contra! hZero
        have hZero : u.1 = 0 := by omega
        exact (ne_of_mem_erase hu) (Prod.ext hZero (by omega))
      have hlt : u.2 < k + 1 := by omega
      rw [Matrix.mul_apply]
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro l _
      rw [Matrix.map_apply, Matrix.map_apply, norm_mul]
      simpa only [one_mul] using mul_le_mul (hG _ _ _) (ih _ hlt (hlt.le.trans hm) _ _)
        (norm_nonneg _) zero_le_one
    have hA_det : ‖A.det‖ = 1 := hDet _ (lt_of_not_ge h) hm
    have hA_ne : A.det ≠ 0 := fun h0 => by simp [h0] at hA_det
    have hBound := coeff_bound_of_mulVec A 1 (by simpa only [NNReal.coe_one] using hA)
      hA_ne v 1 zero_le_one hForce (i, j)
    simpa only [v, hA_det, NNReal.coe_one, inv_one, one_pow, one_mul] using hBound

set_option maxHeartbeats 850000 in
/-- The first coefficients of the inverse of a normalized power-series
matrix are integral whenever the corresponding original coefficients are. -/
theorem norm_coeff_matrix_rightInverse_le_one_of_prefix
    (Y W : Matrix J J K⟦X⟧) (hYW : Y * W = 1)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1) (n : ℕ)
    (hY : ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m (Y i j)‖ ≤ 1) :
    ∀ m ≤ n, ∀ i j, ‖PowerSeries.coeff K m (W i j)‖ ≤ 1 := by
  have hW₀ : W.map (PowerSeries.coeff K 0) = 1 := by
    have hZ : (PowerSeries.constantCoeff K).mapMatrix Y = 1 := by
      ext i j : 1
      change PowerSeries.constantCoeff K (Y i j) = _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact congrArg (fun A : Matrix J J K => A i j) hY₀
    have h := congrArg (fun A : Matrix J J K⟦X⟧ => (PowerSeries.constantCoeff K).mapMatrix A) hYW
    simp only [map_mul, map_one] at h
    rw [hZ, one_mul] at h
    ext i j : 1
    change PowerSeries.coeff K 0 (W i j) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun A : Matrix J J K => A i j) h
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm i j
    by_cases h : m = 0
    · subst m
      have h := congrArg (fun A : Matrix J J K => A i j) hW₀
      change PowerSeries.coeff K 0 (W i j) = (1 : Matrix J J K) i j at h
      rw [h, Matrix.one_apply]
      split_ifs <;> simp
    let s := (antidiagonal m).erase (0, m)
    let f (u : ℕ × ℕ) := (Y.map (PowerSeries.coeff K u.1) *
      W.map (PowerSeries.coeff K u.2)) i j
    have hSum : (∑ u ∈ s, f u) + PowerSeries.coeff K m (W i j) = 0 := by
      have hCoeff := congrArg (fun A : Matrix J J K⟦X⟧ => PowerSeries.coeff K m (A i j)) hYW
      change PowerSeries.coeff K m ((Y * W) i j) = PowerSeries.coeff K m ((1 : Matrix J J K⟦X⟧) i j) at hCoeff
      have hMem : (0, m) ∈ antidiagonal m := mem_antidiagonal.mpr (zero_add m)
      rw [coeff_mul_matrix, ← sum_erase_add (antidiagonal m) f hMem,
        show f (0, m) = PowerSeries.coeff K m (W i j) by
          dsimp only [f]; rw [hY₀, one_mul]; rfl] at hCoeff
      rw [Matrix.one_apply] at hCoeff
      split_ifs at hCoeff <;> simpa [PowerSeries.coeff_one, h, s, f] using hCoeff
    have hCoeff : PowerSeries.coeff K m (W i j) = -(∑ u ∈ s, f u) := by
      exact eq_neg_of_add_eq_zero_right hSum
    rw [hCoeff, norm_neg]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro u hu
    change u ∈ (antidiagonal m).erase (0, m) at hu
    have hTotal : u.1 + u.2 = m := mem_antidiagonal.mp (mem_of_mem_erase hu)
    have hPos : 0 < u.1 := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact (ne_of_mem_erase hu) (Prod.ext hz (by omega))
    have hlt : u.2 < m := by omega
    change ‖(Y.map (PowerSeries.coeff K u.1) * W.map (PowerSeries.coeff K u.2)) i j‖ ≤ 1
    rw [Matrix.mul_apply]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro l _
    rw [Matrix.map_apply, Matrix.map_apply, norm_mul]
    simpa only [one_mul] using mul_le_mul (hY _ (by omega) _ _) (ih _ hlt (hlt.le.trans hm) _ _)
      (norm_nonneg _) zero_le_one

set_option maxHeartbeats 900000 in
/-- The coefficient prefix obeys a recurrence controlled by the split commutator spectrum. -/
theorem exists_eulerReduction_prefix_bound
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CharZero K]
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (C : ℝ≥0) (hC : 1 ≤ C) (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ C)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1) {ι : Type*}
    (s : Finset ι) (a : ι → ℚ)
    (hChar : (eulerCommutatorMatrix M).charpoly = ∏ k ∈ s, (X - Polynomial.C ((a k : ℚ) : K))) :
    let L : ℝ≥0 := C ^ Fintype.card (J × J)
    let N := s.sup fun k => (a k).num.natAbs
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ (∀ n i j, ‖PowerSeries.coeff K n (Y i j)‖ ≤ b n) ∧
      (∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) →
        b (n + 1) ≤ ((L : ℝ) * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) := by
  classical
  let bNN (n : ℕ) : ℝ≥0 := (univ : Finset (J × J)).sup
    fun i => ‖PowerSeries.coeff K n (Y i.1 i.2)‖₊
  let b (n : ℕ) : ℝ := bNN n
  have hb (n : ℕ) (i j : J) : ‖PowerSeries.coeff K n (Y i j)‖ ≤ b n := by
    change (↑‖PowerSeries.coeff K n (Y i j)‖₊ : ℝ) ≤ (bNN n : ℝ)
    exact NNReal.coe_le_coe.mpr
      (le_sup (f := fun i : J × J => ‖PowerSeries.coeff K n (Y i.1 i.2)‖₊) (mem_univ (i, j)))
  let N := s.sup fun k => (a k).num.natAbs
  let L : ℝ≥0 := C ^ Fintype.card (J × J)
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨b, fun n => NNReal.coe_nonneg (bNN n), hb, ?_⟩
  intro n hn c hc
  let m := n + 1
  let A := Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M
  let v (i : J × J) := PowerSeries.coeff K m (Y i.1 i.2)
  have hc₀ : 0 ≤ c := (NNReal.coe_nonneg (bNN 0)).trans (hc 0 (Nat.zero_le n))
  have hM : ∀ i j, ‖M i j‖ ≤ C := by
    rw [← eulerReduction_residue_eq_constant G Y M hY hY₀]
    exact hG 0
  have hA (i j : J × J) : ‖A i j‖ ≤ C := by
    change ‖(Matrix.scalar (J × J) (m : K)) i j - (eulerCommutatorMatrix M) i j‖ ≤ C
    rw [sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact (norm_natCast_le_one K m).trans hCR
      · simp
    · rw [norm_neg]
      simp only [eulerCommutatorMatrix, Matrix.of_apply, sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · split_ifs
        · exact hM _ _
        · simp
      · rw [norm_neg]
        split_ifs
        · exact hM _ _
        · simp
  have hNe (k : ι) (hk : k ∈ s) : ((m : ℕ) : ℚ) ≠ a k := by
    intro he
    have hnum := congrArg (fun x : ℚ => x.num.natAbs) he
    simp only [Rat.num_natCast, Int.natAbs_natCast] at hnum
    have hle : m ≤ N := hnum ▸ (le_sup (f := fun k => (a k).num.natAbs) hk)
    exact (Nat.not_succ_le_self n) (hle.trans hn)
  have hNeK (k : ι) (hk : k ∈ s) : (m : K) - ((a k : ℚ) : K) ≠ 0 := by
    intro hz
    apply hNe k hk
    exact (Rat.cast_injective (α := K)) (by simpa only [Rat.cast_natCast] using sub_eq_zero.mp hz)
  have hDet : A.det = ∏ k ∈ s, ((m : K) - ((a k : ℚ) : K)) := by
    change (Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M).det = _
    rw [det_scalar_sub_eq_eval_charpoly, hChar, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have hDet₀ : A.det ≠ 0 := hDet ▸ Finset.prod_ne_zero_iff.mpr hNeK
  have hWeight : ‖A.det‖⁻¹ = ∏ k ∈ s, padicRationalDivisorFactor p (a k) n := by
    rw [hDet, norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [padicRationalDivisorFactor, ← show m = n + 1 from rfl, if_neg (hNe k hk)]
    rw [← norm_algebraMap' K ((m : ℚ_[p]) - ((a k : ℚ) : ℚ_[p]))]
    simp only [map_sub, map_natCast, map_ratCast]
  have hForce (i : J × J) : ‖(A *ᵥ v) i‖ ≤ (C : ℝ) * c := by
    rw [eulerReduction_coeff_recurrence G Y M hY hY₀ n i]
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro u hu
    have hSum := mem_antidiagonal.mp (mem_of_mem_erase hu)
    have hPositive : 0 < u.1 := by
      apply Nat.pos_of_ne_zero
      intro huz
      have hEq : u = (0, m) := Prod.ext huz (by simpa only [huz, zero_add] using hSum)
      exact (ne_of_mem_erase hu) hEq
    have hu₂ : u.2 ≤ n := by omega
    rw [Matrix.mul_apply]
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro l _
    rw [Matrix.map_apply, Matrix.map_apply, norm_mul]
    exact mul_le_mul (hG _ _ _) ((hb _ _ _).trans (hc _ hu₂)) (norm_nonneg _) (by positivity)
  have hRHS : 0 ≤ ((L : ℝ) * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c := by
    rw [← hWeight]
    positivity
  change ((bNN m : ℝ≥0) : ℝ) ≤ ((L : ℝ) * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c
  lift (((L : ℝ) * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) to ℝ≥0 using hRHS with q hq
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  rw [hq, ← hWeight]
  have hCard : 1 ≤ Fintype.card (J × J) := Fintype.card_pos_iff.mpr ⟨i⟩
  calc
    ‖v i‖ ≤ ‖A.det‖⁻¹ * ((C : ℝ) ^ (Fintype.card (J × J) - 1) * ((C : ℝ) * c)) :=
      coeff_bound_of_mulVec A C hA hDet₀ v _ (by positivity) hForce i
    _ = (‖A.det‖⁻¹ * ((C : ℝ) ^ (Fintype.card (J × J) - 1) * (C : ℝ))) * c := by ring
    _ = _ := by
      rw [← pow_succ, Nat.sub_add_cancel hCard, mul_comm ‖A.det‖⁻¹, show L = C ^ Fintype.card (J × J) from rfl,
        NNReal.coe_pow]

/-- The ordinary radius of the normalized Euler reduction has a uniform
lower bound in terms of the coefficient norm and the rational commutator spectrum. -/
theorem factorial_div_le_matrixPowerSeriesRadius_of_bounded_eulerReduction
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CharZero K]
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (C : ℝ≥0) (hC : 1 ≤ C) (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ C)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1) {ι : Type*}
    (s : Finset ι) (a : ι → ℚ) (hDen : ∀ k ∈ s, ¬ p ∣ (a k).den)
    (hChar : (eulerCommutatorMatrix M).charpoly = ∏ k ∈ s, (X - Polynomial.C ((a k : ℚ) : K))) :
    (padicFactorialRadius p : ℝ≥0∞) ^ s.card / (C : ℝ≥0∞) ^ Fintype.card (J × J) ≤
      matrixPowerSeriesRadius Y := by
  obtain ⟨b, _, hb, hStep⟩ := exists_eulerReduction_prefix_bound p G Y M C hC hG hY hY₀ s a hChar
  rw [← ENNReal.coe_pow]
  exact factorial_div_le_matrixPowerSeriesRadius_of_padicRationalDivisorRecurrence p s a hDen Y
    (C ^ Fintype.card (J × J)) (one_le_pow₀ hC) b _ hb hStep

/-- The normalized Euler reduction of a coefficientwise integral matrix has
uniform positive ordinary radius if the characteristic polynomial of its
commutator factors over the p-integral rationals. -/
theorem factorial_le_matrixPowerSeriesRadius_of_eulerReduction
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CharZero K]
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ 1)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1) {ι : Type*}
    (s : Finset ι) (a : ι → ℚ) (hDen : ∀ k ∈ s, ¬ p ∣ (a k).den)
    (hChar : (eulerCommutatorMatrix M).charpoly = ∏ k ∈ s, (X - C ((a k : ℚ) : K))) :
    (padicFactorialRadius p : ℝ≥0∞) ^ s.card ≤ matrixPowerSeriesRadius Y := by
  simpa only [ENNReal.coe_one, one_pow, div_one] using
    factorial_div_le_matrixPowerSeriesRadius_of_bounded_eulerReduction p G Y M 1 le_rfl
      (by simpa only [NNReal.coe_one] using hG) hY hY₀ s a hDen hChar

set_option maxHeartbeats 1300000 in
/-- The two complementary coefficient supports of a normalized Frobenius
gauge make its integrality an induction using only unit small-divisor
determinants. -/
theorem norm_supportedEulerGauge_coeff_le_one
    (p : ℕ) (V A G : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hEq : V.map powerSeriesEuler + V * A = G * V)
    (hV₀ : V.map (PowerSeries.coeff K 0) = 1)
    (hA₀ : A.map (PowerSeries.coeff K 0) = M)
    (hG₀ : G.map (PowerSeries.coeff K 0) = M)
    (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ 1)
    (hVSupp : ∀ m : ℕ, 0 < m → p ∣ m → ∀ i j, PowerSeries.coeff K m (V i j) = 0)
    (hASupp : ∀ m : ℕ, ¬p ∣ m → ∀ i j, PowerSeries.coeff K m (A i j) = 0)
    (hDet : ∀ m : ℕ, ¬p ∣ m →
      ‖(Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M).det‖ = 1) :
    ∀ n i j, ‖PowerSeries.coeff K n (V i j)‖ ≤ 1 ∧ ‖PowerSeries.coeff K n (A i j)‖ ≤ 1 := by
  have hM (i j : J) : ‖M i j‖ ≤ 1 := by
    rw [← hG₀]
    exact hG 0 i j
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j
    by_cases hm : m = 0
    · subst m
      have hV := congrArg (fun Q : Matrix J J K => Q i j) hV₀
      have hA := congrArg (fun Q : Matrix J J K => Q i j) hA₀
      change PowerSeries.coeff K 0 (V i j) = (1 : Matrix J J K) i j at hV
      change PowerSeries.coeff K 0 (A i j) = M i j at hA
      rw [hV, hA, Matrix.one_apply]
      exact ⟨by split_ifs <;> simp, hM i j⟩
    let s := antidiagonal m
    let t := s.erase (0, m)
    let u := t.erase (m, 0)
    let b (i : J × J) := PowerSeries.coeff K m (V i.1 i.2)
    let c (i : J × J) := PowerSeries.coeff K m (A i.1 i.2)
    let N := Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M
    let F (i j : J) (v : ℕ × ℕ) :=
      (G.map (PowerSeries.coeff K v.1) * V.map (PowerSeries.coeff K v.2)) i j
    let H (i j : J) (v : ℕ × ℕ) :=
      (V.map (PowerSeries.coeff K v.1) * A.map (PowerSeries.coeff K v.2)) i j
    let g (i j : J) := (∑ v ∈ t, F i j v) - ∑ v ∈ u, H i j v
    have hMem₀ : (0, m) ∈ s := mem_antidiagonal.mpr (zero_add m)
    have hMem₁ : (m, 0) ∈ t :=
      mem_erase.mpr ⟨fun h => hm (congrArg Prod.fst h), mem_antidiagonal.mpr (add_zero m)⟩
    have hCoeff (i : J × J) : (N *ᵥ b) i + c i = g i.1 i.2 := by
      have hh := congrArg (fun Q : Matrix J J K⟦X⟧ => PowerSeries.coeff K m (Q i.1 i.2)) hEq
      simp only [Matrix.add_apply, map_add, Matrix.map_apply, coeff_powerSeriesEuler] at hh
      rw [coeff_mul_matrix, coeff_mul_matrix] at hh
      change (m : K) * b i + (∑ v ∈ s, H i.1 i.2 v) = ∑ v ∈ s, F i.1 i.2 v at hh
      rw [← sum_erase_add s (H i.1 i.2) hMem₀, ← sum_erase_add s (F i.1 i.2) hMem₀,
        ← sum_erase_add t (H i.1 i.2) hMem₁] at hh
      have hA : H i.1 i.2 (0, m) = c i := by
        dsimp only [H, c]; rw [hV₀, one_mul]; rfl
      have hV : H i.1 i.2 (m, 0) = (V.map (PowerSeries.coeff K m) * M) i.1 i.2 := by simp only [H, hA₀]
      have hGV : F i.1 i.2 (0, m) = (M * V.map (PowerSeries.coeff K m)) i.1 i.2 := by simp only [F, hG₀]
      rw [hA, hV, hGV] at hh
      change ((Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M) *ᵥ b) i + c i = _
      rw [Matrix.sub_mulVec, Pi.sub_apply]
      change ((Matrix.diagonal (fun _ : J × J => (m : K))) *ᵥ b) i -
        (eulerCommutatorMatrix M *ᵥ b) i + c i = _
      rw [Matrix.diagonal_const_mulVec]
      change ((m : K) • b) i - (eulerCommutatorMatrix M *ᵥ
        fun j : J × J => (V.map (PowerSeries.coeff K m)) j.1 j.2) i + c i = _
      rw [eulerCommutatorMatrix_mulVec]
      change (m : K) * b i -
        ((M * V.map (PowerSeries.coeff K m)) i.1 i.2 -
          (V.map (PowerSeries.coeff K m) * M) i.1 i.2) + c i = g i.1 i.2
      dsimp only [g, t, u] at hh ⊢
      linear_combination hh
    have hForce (i j : J) : ‖g i j‖ ≤ 1 := by
      change ‖(∑ v ∈ t, F i j v) - ∑ v ∈ u, H i j v‖ ≤ _
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro v hv
        change v ∈ (antidiagonal m).erase (0, m) at hv
        have hSum : v.1 + v.2 = m := mem_antidiagonal.mp (mem_of_mem_erase hv)
        have hv₂ : v.2 < m := by
          by_contra! h
          exact (ne_of_mem_erase hv) (Prod.ext (by omega) (by omega))
        rw [show F i j v = (G.map (PowerSeries.coeff K v.1) *
          V.map (PowerSeries.coeff K v.2)) i j by rfl, Matrix.mul_apply]
        apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro k _
        rw [Matrix.map_apply, Matrix.map_apply, norm_mul]
        exact mul_le_one₀ (hG _ _ _) (norm_nonneg _) (ih _ hv₂ _ _).1
      · rw [norm_neg]
        apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro v hv
        change v ∈ ((antidiagonal m).erase (0, m)).erase (m, 0) at hv
        have hvt : v ∈ (antidiagonal m).erase (0, m) := mem_of_mem_erase hv
        have hSum : v.1 + v.2 = m := mem_antidiagonal.mp (mem_of_mem_erase hvt)
        have hv₁ : v.1 < m := by
          by_contra! h
          exact (ne_of_mem_erase hv) (Prod.ext (by omega) (by omega))
        have hv₂ : v.2 < m := by
          by_contra! h
          exact (ne_of_mem_erase hvt) (Prod.ext (by omega) (by omega))
        rw [show H i j v = (V.map (PowerSeries.coeff K v.1) *
          A.map (PowerSeries.coeff K v.2)) i j by rfl, Matrix.mul_apply]
        apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro k _
        rw [Matrix.map_apply, Matrix.map_apply, norm_mul]
        exact mul_le_one₀ (ih _ hv₁ _ _).1 (norm_nonneg _) (ih _ hv₂ _ _).2
    by_cases hd : p ∣ m
    · have hZero : b = 0 := funext fun ij => hVSupp m (Nat.pos_of_ne_zero hm) hd ij.1 ij.2
      have he := hCoeff (i, j)
      rw [hZero, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at he
      refine ⟨?_, ?_⟩
      · simpa only [hVSupp m (Nat.pos_of_ne_zero hm) hd, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
      · change ‖c (i, j)‖ ≤ 1
        rw [he]
        exact hForce i j
    · have hNV (i : J × J) : ‖(N *ᵥ b) i‖ ≤ 1 := by
        have he := hCoeff i
        have hZero : c i = 0 := hASupp m hd i.1 i.2
        rw [hZero, add_zero] at he
        rw [he]
        exact hForce i.1 i.2
      have hN (a b : J × J) : ‖N a b‖ ≤ 1 := by
        change ‖((Matrix.scalar (J × J) (m : K)) -
          eulerCommutatorMatrix M) a b‖ ≤ 1
        rw [Matrix.sub_apply, sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
          split_ifs
          · exact norm_natCast_le_one _ _
          · simp
        · rw [norm_neg]
          simp only [eulerCommutatorMatrix, Matrix.of_apply, sub_eq_add_neg]
          refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
          · split_ifs
            · exact hM _ _
            · simp
          · rw [norm_neg]
            split_ifs
            · exact hM _ _
            · simp
      have hND : ‖N.det‖ = 1 := hDet m hd
      have hN₀ : N.det ≠ 0 := fun h => by simp [h] at hND
      have hV := coeff_bound_of_mulVec N 1 (by simpa only [NNReal.coe_one] using hN)
        hN₀ b 1 zero_le_one hNV (i, j)
      refine ⟨?_, ?_⟩
      · simpa only [b, hND, NNReal.coe_one, inv_one, one_pow, one_mul] using hV
      · rw [hASupp m hd, norm_zero]
        exact zero_le_one

end EValuesFactorization
