import EValuesFactorization.GaussNorm

/-! Substituting a polynomial close to a pure power preserves the disk norm. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ≥0} [Fact (0 < r)]

private theorem gaussNNNorm_pow (P : K[X]) (n : ℕ) :
    gaussNNNorm r (P ^ n) = gaussNNNorm r P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (C : K →+* K[X]), gaussNNNorm_C, nnnorm_one]
  | succ n ih =>
    rw [pow_succ, gaussNNNorm_mul (Fact.out : 0 < r), ih, pow_succ]

omit [Fact (0 < r)] in
private theorem gaussNNNorm_sum_le {ι : Type*} (s : Finset ι) (P : ι → K[X]) (M : ℝ≥0)
    (h : ∀ i ∈ s, gaussNNNorm r (P i) ≤ M) :
    gaussNNNorm r (∑ i ∈ s, P i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussNNNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (gaussNNNorm_add_le_max r _ _).trans (max_le
      (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem gaussNNNorm_X_pow (m : ℕ) :
    gaussNNNorm r (X ^ m : K[X]) = r ^ m := by
  rw [gaussNNNorm_pow]
  simp [gaussNNNorm, Polynomial.support_X (one_ne_zero : (1 : K) ≠ 0)]

private theorem gaussNNNorm_comp_sub_comp_X_pow_le
    (P Q : K[X]) (m : ℕ) (hP : gaussNNNorm r P = r ^ m)
    (δ : ℝ≥0) (hδ : gaussNNNorm r (P - X ^ m) ≤ δ * r ^ m) :
    gaussNNNorm r (Q.comp P - Q.comp (X ^ m)) ≤ δ * gaussNNNorm (r ^ m) Q := by
  let B : K[X] := X ^ m
  have hB : gaussNNNorm r B = r ^ m := gaussNNNorm_X_pow m
  have hPow (n : ℕ) : gaussNNNorm r (P ^ n - B ^ n) ≤ δ * (r ^ m) ^ n := by
    induction n with
    | zero => simp [gaussNNNorm_zero]
    | succ n ih =>
      have hRewrite : P ^ (n + 1) - B ^ (n + 1) =
          P * (P ^ n - B ^ n) + (P - B) * B ^ n := by
        rw [pow_succ', pow_succ']
        ring
      rw [hRewrite]
      apply (gaussNNNorm_add_le_max r _ _).trans
      rw [gaussNNNorm_mul (Fact.out : 0 < r), gaussNNNorm_mul (Fact.out : 0 < r), hP,
        gaussNNNorm_pow, hB]
      apply max_le
      · exact (mul_le_mul_left' ih _).trans_eq (by rw [pow_succ]; ring)
      · exact (mul_le_mul_right' hδ _).trans_eq (by rw [pow_succ]; ring)
  change gaussNNNorm r (Q.comp P - Q.comp B) ≤ _
  rw [Polynomial.comp_eq_sum_left, Polynomial.comp_eq_sum_left]
  simp only [Polynomial.sum, ← Finset.sum_sub_distrib, ← mul_sub]
  apply gaussNNNorm_sum_le
  intro n _
  rw [gaussNNNorm_mul (Fact.out : 0 < r), gaussNNNorm_C]
  have ho := mul_le_mul_left' (hPow n) ‖Q.coeff n‖₊
  refine ho.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_left' (gaussNNNorm_coeff_le (r ^ m) Q n) δ

/-- Polynomial substitution by a parameter that differs from `X^m` by a
strictly smaller function is isometric between the two weighted disks. -/
theorem gaussNNNorm_comp_eq_of_near_power (P Q : K[X]) {m : ℕ} (hm : 0 < m)
    (hP : gaussNNNorm r P = r ^ m) (hClose : gaussNNNorm r (P - X ^ m) < r ^ m) :
    gaussNNNorm r (Q.comp P) = gaussNNNorm (r ^ m) Q := by
  by_cases hQ : Q = 0
  · simp [hQ, gaussNNNorm_zero]
  let δ := gaussNNNorm r (P - X ^ m) / r ^ m
  have hδ : δ < 1 := (div_lt_one (pow_pos Fact.out m)).mpr hClose
  have hδ' : gaussNNNorm r (P - X ^ m) ≤ δ * r ^ m :=
    (div_mul_cancel₀ _ (pow_pos (Fact.out : 0 < r) m).ne').symm.le
  let A := Q.comp P
  let B := Q.comp (X ^ m)
  have hB : gaussNNNorm r B = gaussNNNorm (r ^ m) Q := by
    change gaussNNNorm r (Q.comp (X ^ m)) = _
    rw [← Polynomial.expand_eq_comp_X_pow]
    exact gaussNNNorm_expand r hm Q
  have hPos : 0 < gaussNNNorm (r ^ m) Q :=
    pos_iff_ne_zero.mpr fun h => hQ (eq_zero_of_gaussNNNorm_eq_zero (pow_pos Fact.out m) h)
  have hDiff : gaussNNNorm r (A - B) < gaussNNNorm (r ^ m) Q :=
    (gaussNNNorm_comp_sub_comp_X_pow_le P Q m hP δ hδ').trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hδ hPos)
  have hA : gaussNNNorm r A ≤ max (gaussNNNorm r B) (gaussNNNorm r (A - B)) := by
    have h := gaussNNNorm_add_le_max r B (A - B)
    have hEq : B + (A - B) = A := by ring
    rwa [hEq] at h
  have hB' : gaussNNNorm r B ≤ max (gaussNNNorm r A) (gaussNNNorm r (A - B)) := by
    have h := gaussNNNorm_add_le_max r A (-(A - B))
    have hEq : A + -(A - B) = B := by ring
    rwa [hEq, gaussNNNorm_neg] at h
  rw [hB] at hB'
  exact le_antisymm (hA.trans (max_le hB.le hDiff.le))
    ((le_max_iff.mp hB').resolve_right (not_le_of_gt hDiff))

variable {m : ℕ} [Fact (0 < r ^ m)]

private def polynomialNearPowerSubstitution (P : K[X]) :
    GaussPolynomial K (r ^ m) →+* GaussPolynomial K r :=
  Polynomial.eval₂RingHom Polynomial.C P

private theorem polynomialNearPowerSubstitution_isometry (P : K[X]) (hm : 0 < m)
    (hP : gaussNNNorm r P = r ^ m) (hClose : gaussNNNorm r (P - X ^ m) < r ^ m) :
    Isometry (polynomialNearPowerSubstitution (r := r) (m := m) P) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm r (((a - b : GaussPolynomial K (r ^ m)) : K[X]).comp P) : ℝ) =
    (gaussNNNorm (r ^ m) ((a - b : GaussPolynomial K (r ^ m)) : K[X]) : ℝ)
  exact_mod_cast gaussNNNorm_comp_eq_of_near_power P _ hm hP hClose

/-- Analytic substitution by a near-power parameter on the two closed disks. -/
def nearPowerSubstitution (P : K[X]) (hm : 0 < m)
    (hP : gaussNNNorm r P = r ^ m) (hClose : gaussNNNorm r (P - X ^ m) < r ^ m) :
    TateDisk K (r ^ m) →+* TateDisk K r :=
  mapRingHom (polynomialNearPowerSubstitution P)
    (polynomialNearPowerSubstitution_isometry P hm hP hClose).continuous

/-- The near-power pullback is isometric on the entire Tate disk. -/
theorem isometry_nearPowerSubstitution (P : K[X]) (hm : 0 < m)
    (hP : gaussNNNorm r P = r ^ m) (hClose : gaussNNNorm r (P - X ^ m) < r ^ m) :
    Isometry (nearPowerSubstitution P hm hP hClose) :=
  (polynomialNearPowerSubstitution_isometry P hm hP hClose).completion_map

@[simp] theorem nearPowerSubstitution_coe (P : K[X]) (hm : 0 < m)
    (hP : gaussNNNorm r P = r ^ m) (hClose : gaussNNNorm r (P - X ^ m) < r ^ m)
    (Q : GaussPolynomial K (r ^ m)) :
    nearPowerSubstitution P hm hP hClose (Q : TateDisk K (r ^ m)) =
      (↑(show GaussPolynomial K r from (Q : K[X]).comp P) : TateDisk K r) :=
  UniformSpace.Completion.map_coe
    (polynomialNearPowerSubstitution_isometry P hm hP hClose).uniformContinuous Q

end EValuesFactorization.TateDisk
