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
def eulerCommutatorMatrix (M : Matrix J J K) : Matrix (J × J) (J × J) K :=
  Matrix.of fun i j =>
    (if i.2 = j.2 then M i.1 j.1 else 0) - (if i.1 = j.1 then M j.2 i.2 else 0)

omit [IsUltrametricDist K] in
theorem eulerCommutatorMatrix_mulVec (M V : Matrix J J K) (i : J × J) :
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

set_option maxHeartbeats 900000 in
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
  have hL : 1 ≤ L := one_le_pow₀ hC
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  rw [← ENNReal.coe_pow]
  apply factorial_div_le_matrixPowerSeriesRadius_of_padicRationalDivisorRecurrence p s a hDen Y L hL b N hb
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
  change ((bNN m : ℝ≥0) : ℝ) ≤ _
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

end EValuesFactorization
