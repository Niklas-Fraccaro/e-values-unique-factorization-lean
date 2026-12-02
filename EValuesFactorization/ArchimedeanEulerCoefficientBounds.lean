import EValuesFactorization.EulerReductionSmallDivisors

/-! Archimedean coefficient bounds for a normalized regular-singular reduction. -/

noncomputable section

open Finset StrictEUnit
open scoped PowerSeries Matrix NNReal

namespace EValuesFactorization

variable {K J : Type*} [NontriviallyNormedField K] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
private theorem nnnorm_matrix_mul_le_card (A B : Matrix J J K) (a b : ℝ≥0)
    (hA : ∀ i j, ‖A i j‖₊ ≤ a) (hB : ∀ i j, ‖B i j‖₊ ≤ b) (i j : J) :
    ‖(A * B) i j‖₊ ≤ (Fintype.card J : ℝ≥0) * a * b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : J, ‖A i k * B k j‖₊ := nnnorm_sum_le _ _
    _ ≤ ∑ _k : J, a * b :=
      sum_le_sum fun k _ => by rw [nnnorm_mul]; exact mul_le_mul' (hA _ _) (hB _ _)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

set_option maxHeartbeats 1400000 in
/-- At an archimedean norm, exponential bounds on the coefficients of the
Euler matrix imply exponential bounds on its normalized reduction.
The large-index derivative dominates the fixed residue commutator. -/
theorem exists_archimedean_eulerReduction_coeff_bound
    (hNat : ∀ n : ℕ, ‖(n : K)‖ = (n : ℝ))
    (G Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : Y.map (PowerSeries.coeff K 0) = 1)
    (C B : ℝ≥0) (hB : 1 ≤ B) (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖₊ ≤ C * B ^ n) :
    ∃ A L : ℝ≥0, 0 < A ∧ 1 ≤ L ∧ ∀ n i j, ‖PowerSeries.coeff K n (Y i j)‖₊ ≤ A * L ^ n := by
  classical
  let d : ℝ≥0 := Fintype.card J
  let m₀ : ℝ≥0 := (univ : Finset (J × J)).sup (fun i => ‖M i.1 i.2‖₊)
  let c₀ : ℝ≥0 := 2 * d * m₀
  let b (n : ℕ) : ℝ≥0 := (univ : Finset (J × J)).sup
    (fun i => ‖PowerSeries.coeff K n (Y i.1 i.2)‖₊)
  let L := max B (4 * d * C * B)
  have hBL : B ≤ L := le_max_left _ _
  have hL : 1 ≤ L := hB.trans hBL
  have hLarge : d * C * B ≤ L / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 4)).mpr
    calc
      _ = 4 * d * C * B := by ring
      _ ≤ _ := le_max_right _ _
  have hCoeff (n : ℕ) (i j : J) : ‖PowerSeries.coeff K n (Y i j)‖₊ ≤ b n :=
    le_sup (f := fun i : J × J => ‖PowerSeries.coeff K n (Y i.1 i.2)‖₊) (mem_univ (i, j))
  have hM (i j : J) : ‖M i j‖₊ ≤ m₀ :=
    le_sup (f := fun i : J × J => ‖M i.1 i.2‖₊) (mem_univ (i, j))
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (c₀ : ℝ))
  let A := max 1 ((range (N + 1)).sup b)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (m : ℕ) : b m ≤ A * L ^ m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ N
      · exact (le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hm))).trans
          ((le_max_right _ _).trans (le_mul_of_one_le_right (zero_le _) (one_le_pow₀ hL)))
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let m := n + 1
      let V := Y.map (PowerSeries.coeff K m)
      let s := (antidiagonal m).erase (0, m)
      let F (i j : J) := ∑ u ∈ s,
        (G.map (PowerSeries.coeff K u.1) * Y.map (PowerSeries.coeff K u.2)) i j
      have hCard : s.card = m := by
        rw [show s = (antidiagonal m).erase (0, m) from rfl,
          card_erase_of_mem (mem_antidiagonal.mpr (zero_add m)), Nat.card_antidiagonal]
        omega
      have hForce (i j : J) : ‖F i j‖₊ ≤ (m : ℝ≥0) * (A * L ^ m / 4) := by
        change ‖∑ u ∈ s, _‖₊ ≤ _
        apply (nnnorm_sum_le _ _).trans
        calc
          _ ≤ ∑ _u ∈ s, A * L ^ m / 4 := by
            apply sum_le_sum
            intro u hu
            have huTotal : u.1 + u.2 = m := mem_antidiagonal.mp (mem_of_mem_erase hu)
            have hu₁ : 0 < u.1 := by
              apply Nat.pos_of_ne_zero
              intro hz
              exact (ne_of_mem_erase hu) (Prod.ext hz (by simpa only [hz, zero_add] using huTotal))
            have hu₂ : u.2 < m := by omega
            have hPow : B ^ u.1 ≤ B * L ^ (u.1 - 1) := by
              calc
                _ = B * B ^ (u.1 - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hu₁)]
                _ ≤ _ := mul_le_mul_left' (pow_le_pow_left' hBL _) _
            have hExp : u.1 - 1 + u.2 = m - 1 := by omega
            have hmPos : 1 ≤ m := Nat.succ_pos _
            calc
              _ ≤ d * (C * B ^ u.1) * (A * L ^ u.2) :=
                nnnorm_matrix_mul_le_card _ _ _ _ (hG u.1)
                  (fun k l => (hCoeff u.2 k l).trans (ih _ hu₂)) i j
              _ ≤ d * (C * (B * L ^ (u.1 - 1))) * (A * L ^ u.2) :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hPow)) le_rfl
              _ = (d * C * B) * (A * L ^ (m - 1)) := by rw [← hExp, pow_add]; ring
              _ ≤ (L / 4) * (A * L ^ (m - 1)) := mul_le_mul_right' hLarge _
              _ = _ := by
                rw [show L ^ m = L ^ (m - 1) * L from by rw [← pow_succ, Nat.sub_add_cancel hmPos]]
                simp only [div_eq_mul_inv]
                ring
          _ = _ := by rw [sum_const, hCard, nsmul_eq_mul]
      have hCommutator (i j : J) : ‖(M * V) i j - (V * M) i j‖₊ ≤ c₀ * b m := by
        apply (nnnorm_sub_le _ _).trans
        calc
          _ ≤ d * m₀ * b m + d * b m * m₀ :=
            add_le_add (nnnorm_matrix_mul_le_card _ _ _ _ hM (hCoeff m) i j)
              (nnnorm_matrix_mul_le_card _ _ _ _ (hCoeff m) hM i j)
          _ = _ := by dsimp only [c₀]; ring
      have hEntry (i j : J) :
          (m : ℝ≥0) * ‖V i j‖₊ ≤ (m : ℝ≥0) * (A * L ^ m / 4) + c₀ * b m := by
        have hEq := eulerReduction_coeff_recurrence G Y M hY hY₀ n (i, j)
        change ((Matrix.scalar (J × J) (m : K) - eulerCommutatorMatrix M) *ᵥ
          fun l : J × J => V l.1 l.2) (i, j) = F i j at hEq
        rw [Matrix.sub_mulVec, Pi.sub_apply] at hEq
        change ((Matrix.diagonal (fun _ : J × J => (m : K))) *ᵥ
            fun l : J × J => V l.1 l.2) (i, j) -
          (eulerCommutatorMatrix M *ᵥ fun l : J × J => V l.1 l.2) (i, j) = _ at hEq
        rw [Matrix.diagonal_const_mulVec, eulerCommutatorMatrix_mulVec] at hEq
        change (m : K) * V i j - ((M * V) i j - (V * M) i j) = F i j at hEq
        have hSum : (m : K) * V i j = F i j + ((M * V) i j - (V * M) i j) :=
          eq_add_of_sub_eq hEq
        have hnCast : ‖(m : K)‖₊ = (m : ℝ≥0) :=
          NNReal.coe_injective (by simpa only [NNReal.coe_natCast] using hNat m)
        calc
          _ = ‖(m : K) * V i j‖₊ := by rw [nnnorm_mul, hnCast]
          _ ≤ ‖F i j‖₊ + ‖(M * V) i j - (V * M) i j‖₊ := hSum ▸ nnnorm_add_le _ _
          _ ≤ _ := add_le_add (hForce _ _) (hCommutator _ _)
      have hStep : (m : ℝ≥0) * b m ≤ (m : ℝ≥0) * (A * L ^ m / 4) + c₀ * b m := by
        rw [mul_comm (m : ℝ≥0)]
        change (univ.sup (fun i : J × J => ‖V i.1 i.2‖₊)) * (m : ℝ≥0) ≤ _
        rw [NNReal.finset_sup_mul]
        apply Finset.sup_le
        intro i _
        rw [mul_comm]
        exact hEntry i.1 i.2
      have hReal := NNReal.coe_le_coe.mpr hStep
      push_cast at hReal
      have hmN : 2 * (c₀ : ℝ) ≤ (m : ℝ) := hN.trans (by exact_mod_cast (show N ≤ m by omega))
      have hHalf : (c₀ : ℝ) * (b m : ℝ) ≤ ((m : ℝ) / 2) * (b m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg _)
      have hPos : 0 < (m : ℝ) / 2 := by positivity
      have hTarget : ((m : ℝ) / 2) * (b m : ℝ) ≤ ((m : ℝ) / 2) * ((A : ℝ) * (L : ℝ) ^ m) := by
        nlinarith only [hReal, hHalf, show 0 ≤ (m : ℝ) * (A : ℝ) * (L : ℝ) ^ m by positivity]
      exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_pow] using
        ((mul_le_mul_left hPos).mp hTarget))
  exact ⟨A, L, hA, hL, fun n i j => (hCoeff n i j).trans (hBound n)⟩

private def polynomialCoeffSup (T : Polynomial K) : ℝ≥0 :=
  T.support.sup fun n => ‖T.coeff n‖₊

private theorem nnnorm_coeff_le_polynomialCoeffSup (T : Polynomial K) (n : ℕ) :
    ‖T.coeff n‖₊ ≤ polynomialCoeffSup T := by
  by_cases hn : n ∈ T.support
  · exact le_sup (f := fun n => ‖T.coeff n‖₊) hn
  · simp [Polynomial.not_mem_support_iff.mp hn]

set_option maxHeartbeats 1100000 in
/-- The reciprocal of a polynomial with nonzero constant term has
exponentially bounded formal coefficients. -/
theorem exists_nnnorm_coeff_polynomial_inv_le (T : Polynomial K) (hT : T.coeff 0 ≠ 0) :
    ∃ A B : ℝ≥0, 0 < A ∧ 1 ≤ B ∧
      ∀ n : ℕ, ‖PowerSeries.coeff K n (T : K⟦X⟧)⁻¹‖₊ ≤ A * B ^ n := by
  classical
  let Z := (T : K⟦X⟧)⁻¹
  let A := ‖T.coeff 0‖₊⁻¹
  let B := max 1 (A * ((T.natDegree + 1 : ℕ) : ℝ≥0) * polynomialCoeffSup T)
  have hA : 0 < A := inv_pos.mpr (pos_iff_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hT))
  have hB : 1 ≤ B := le_max_left _ _
  have hLarge : A * ((T.natDegree + 1 : ℕ) : ℝ≥0) * polynomialCoeffSup T ≤ B := le_max_right _ _
  have hT₀ : PowerSeries.constantCoeff K (T : K⟦X⟧) = T.coeff 0 := Polynomial.constantCoeff_coe T
  refine ⟨A, B, hA, hB, fun n => ?_⟩
  change ‖PowerSeries.coeff K n Z‖₊ ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [Z, A, PowerSeries.coeff_inv, hT₀]
    let s := (antidiagonal n).filter (fun u => u.2 < n ∧ T.coeff u.1 ≠ 0)
    let f (u : ℕ × ℕ) := T.coeff u.1 * PowerSeries.coeff K u.2 Z
    have hSum :
        (∑ u ∈ antidiagonal n, if u.2 < n then f u else 0) = ∑ u ∈ s, f u := by
      rw [show s = (antidiagonal n).filter _ from rfl, Finset.sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases hu : u.2 < n
      · by_cases ht : T.coeff u.1 = 0
        · simp [f, hu, ht]
        · simp [hu, ht]
      · simp [hu]
    have hCard : s.card ≤ T.natDegree + 1 := by
      rw [← card_range (T.natDegree + 1)]
      apply card_le_card_of_injOn Prod.fst
      · intro u hu
        exact mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (mem_filter.mp hu).2.2))
      · intro u hu v hv huv
        have huSum := mem_antidiagonal.mp (mem_filter.mp hu).1
        have hvSum := mem_antidiagonal.mp (mem_filter.mp hv).1
        exact Prod.ext huv (by omega)
    have hZ : PowerSeries.coeff K n Z = -(T.coeff 0)⁻¹ * ∑ u ∈ s, f u := by
      change PowerSeries.coeff K n (T : K⟦X⟧)⁻¹ = _
      rw [PowerSeries.coeff_inv, if_neg hn, hT₀]
      simpa only [Polynomial.coeff_coe, f, Z] using
        congrArg (fun a : K => -(T.coeff 0)⁻¹ * a) hSum
    have hSumBound : ‖∑ u ∈ s, f u‖₊ ≤
        ((T.natDegree + 1 : ℕ) : ℝ≥0) * (polynomialCoeffSup T * (A * B ^ (n - 1))) := by
      apply (nnnorm_sum_le _ _).trans
      calc
        _ ≤ ∑ _u ∈ s, polynomialCoeffSup T * (A * B ^ (n - 1)) := by
          apply sum_le_sum
          intro u hu
          have hu₂ := (mem_filter.mp hu).2.1
          rw [show f u = T.coeff u.1 * PowerSeries.coeff K u.2 Z from rfl, nnnorm_mul]
          exact mul_le_mul' (nnnorm_coeff_le_polynomialCoeffSup T _) ((ih _ hu₂).trans
            (mul_le_mul_left' (pow_le_pow_right₀ hB (by omega)) A))
        _ = (s.card : ℝ≥0) * (polynomialCoeffSup T * (A * B ^ (n - 1))) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_right' (by exact_mod_cast hCard) _
    rw [hZ, nnnorm_mul, nnnorm_neg, nnnorm_inv]
    change A * ‖∑ u ∈ s, f u‖₊ ≤ _
    calc
      _ ≤ A * (((T.natDegree + 1 : ℕ) : ℝ≥0) * (polynomialCoeffSup T * (A * B ^ (n - 1)))) :=
        mul_le_mul_left' hSumBound A
      _ = (A * ((T.natDegree + 1 : ℕ) : ℝ≥0) * polynomialCoeffSup T) * (A * B ^ (n - 1)) := by ring
      _ ≤ B * (A * B ^ (n - 1)) := mul_le_mul_right' hLarge _
      _ = _ := by
        rw [show B ^ n = B * B ^ (n - 1) from by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]]
        ring

omit [DecidableEq J] in
set_option maxHeartbeats 1100000 in
/-- A polynomial matrix divided by one polynomial regular at zero has a
common exponential coefficient bound. -/
theorem exists_polynomialQuotient_coeff_bound
    (T : Polynomial K) (U : Matrix J J (Polynomial K)) (hT : T.coeff 0 ≠ 0) :
    ∃ C B : ℝ≥0, 1 ≤ B ∧ ∀ n i j,
      ‖PowerSeries.coeff K n ((T : K⟦X⟧)⁻¹ * (U i j : K⟦X⟧))‖₊ ≤ C * B ^ n := by
  obtain ⟨A, B, _, hB, hInv⟩ := exists_nnnorm_coeff_polynomial_inv_le T hT
  let U₀ : ℝ≥0 := (univ : Finset (J × J)).sup (fun i => polynomialCoeffSup (U i.1 i.2))
  have hU (n : ℕ) (i j : J) : ‖(U i j).coeff n‖₊ ≤ U₀ :=
    (nnnorm_coeff_le_polynomialCoeffSup _ _).trans
      (le_sup (f := fun i : J × J => polynomialCoeffSup (U i.1 i.2)) (mem_univ (i, j)))
  refine ⟨A * U₀, 2 * B, one_le_mul_of_one_le_of_one_le (by norm_num) hB, ?_⟩
  intro n i j
  rw [PowerSeries.coeff_mul]
  apply (nnnorm_sum_le _ _).trans
  have hTwo : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  calc
    _ ≤ ∑ _u ∈ antidiagonal n, (A * B ^ n) * U₀ := by
      apply sum_le_sum
      intro u hu
      have hu₁ : u.1 ≤ n := by have := mem_antidiagonal.mp hu; omega
      rw [nnnorm_mul, Polynomial.coeff_coe]
      exact mul_le_mul' ((hInv _).trans (mul_le_mul_left' (pow_le_pow_right₀ hB hu₁) A)) (hU _ i j)
    _ = ((n + 1 : ℕ) : ℝ≥0) * ((A * B ^ n) * U₀) := by
      rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0) ^ n * ((A * B ^ n) * U₀) :=
      mul_le_mul_right' (by exact_mod_cast hTwo) _
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1200000 in
/-- Archimedean exponential coefficient bounds for the normalized reduction
of a cleared regular-singular Euler equation. -/
theorem exists_archimedean_clearedEulerReduction_coeff_bound
    (hNat : ∀ n : ℕ, ‖(n : K)‖ = (n : ℝ))
    (T : Polynomial K) (U : Matrix J J (Polynomial K)) (hT : T.coeff 0 ≠ 0)
    (Y : Matrix J J K⟦X⟧) (M : Matrix J J K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) :
    ∃ A L : ℝ≥0, 0 < A ∧ 1 ≤ L ∧ ∀ n i j, ‖PowerSeries.coeff K n (Y i j)‖₊ ≤ A * L ^ n := by
  let G : Matrix J J K⟦X⟧ := fun i j => (T : K⟦X⟧)⁻¹ * (U i j : K⟦X⟧)
  have hT' : PowerSeries.constantCoeff K (T : K⟦X⟧) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have hTG : (T : K⟦X⟧) • G = Polynomial.coeToPowerSeries.ringHom.mapMatrix U := by
    ext i j : 1
    change (T : K⟦X⟧) * ((T : K⟦X⟧)⁻¹ * (U i j : K⟦X⟧)) = _
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hT', one_mul]
    rfl
  have hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M := by
    apply eq_sub_of_add_eq
    rw [← hTG, Matrix.smul_mul] at hEq
    ext i j : 1
    have h := congrArg (fun A : Matrix J J K⟦X⟧ => A i j) hEq
    change (T : K⟦X⟧) * (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) i j =
      (T : K⟦X⟧) * (G * Y) i j at h
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hT')).mul_left_cancel h
  have hCoeff₀ : Y.map (PowerSeries.coeff K 0) = 1 := by
    ext i j : 1
    simpa only [Matrix.map_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      congrArg (fun A : Matrix J J K => A i j) hY₀
  obtain ⟨C, B, hB, hG⟩ := exists_polynomialQuotient_coeff_bound T U hT
  exact exists_archimedean_eulerReduction_coeff_bound hNat G Y M hY hCoeff₀ C B hB hG

end EValuesFactorization
