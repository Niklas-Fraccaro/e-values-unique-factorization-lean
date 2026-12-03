import EValuesFactorization.TateDiskBaseChange
import EValuesFactorization.PadicFiniteExtension
import Mathlib.Algebra.GeomSum

/-! A finite set of tame roots of unity recovers the Gauss norm of a polynomial. -/

noncomputable section

open Polynomial Finset
open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem nnnorm_eval_le_unitGaussNorm (P : K[X]) {x : K} (hx : ‖x‖₊ ≤ 1) :
    ‖P.eval x‖₊ ≤ gaussNNNorm 1 P := by
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, eval_eq_sum_range x]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (NNReal.coe_nonneg _)
  intro i _
  rw [norm_mul, norm_pow]
  have hCoeff := gaussNNNorm_coeff_le 1 P i
  rw [one_pow, mul_one] at hCoeff
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (NNReal.coe_le_coe.mpr hx))).trans (NNReal.coe_le_coe.mpr hCoeff)

private theorem sum_rootsOfUnity_ratio_pow {q : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ q)
    (hq : 0 < q) {j k : ℕ} (hj : j < q) (hk : k < q) :
    (∑ i ∈ range q, (ζ ^ k / ζ ^ j) ^ i) = if k = j then (q : K) else 0 := by
  have hζ₀ : ζ ≠ 0 := by
    intro h
    have hPow := hζ.pow_eq_one
    rw [h, zero_pow hq.ne'] at hPow
    exact zero_ne_one hPow
  by_cases h : k = j
  · subst k
    simp [div_self (pow_ne_zero _ hζ₀)]
  · rw [if_neg h]
    have hRatio : ζ ^ k / ζ ^ j ≠ 1 := fun he =>
      h (hζ.injOn_pow (mem_range.mpr hk) (mem_range.mpr hj) ((div_eq_one_iff_eq
        (pow_ne_zero _ hζ₀)).mp he))
    have hPow (n : ℕ) : (ζ ^ n) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hGeom := geom_sum_mul (ζ ^ k / ζ ^ j) q
    rw [div_pow, hPow k, hPow j, div_one, sub_self] at hGeom
    exact (mul_eq_zero.mp hGeom).resolve_right (sub_ne_zero.mpr hRatio)

set_option maxHeartbeats 850000 in
/-- Sampling at a primitive root of tame order larger than the degree
recovers the exact unit Gauss norm of the polynomial. -/
theorem exists_pow_eval_eq_unitGaussNorm {q : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ q)
    (hqNorm : ‖(q : K)‖ = 1) (P : K[X]) (hDegree : P.natDegree < q) :
    ∃ i < q, ‖P.eval (ζ ^ i)‖₊ = gaussNNNorm 1 P := by
  have hq : 0 < q := Nat.zero_le _ |>.trans_lt hDegree
  have hζNorm : ‖ζ‖₊ = 1 := by
    have h : ‖ζ‖₊ ^ q = 1 := by rw [← nnnorm_pow, hζ.pow_eq_one, nnnorm_one]
    exact (pow_eq_one_iff_of_nonneg (zero_le ‖ζ‖₊) hq.ne').mp h
  let bound := (range q).sup fun i => ‖P.eval (ζ ^ i)‖₊
  have hEqual : bound = gaussNNNorm 1 P := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      exact nnnorm_eval_le_unitGaussNorm P (by rw [nnnorm_pow, hζNorm, one_pow])
    · refine Finset.sup_le fun j hj => ?_
      have hjq : j < q := (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt hDegree
      rw [one_pow, mul_one]
      have hRecover : (∑ i ∈ range q, P.eval (ζ ^ i) / (ζ ^ i) ^ j) = P.coeff j * (q : K) := by
        calc
          _ = ∑ i ∈ range q, ∑ k ∈ range q, P.coeff k * ((ζ ^ k / ζ ^ j) ^ i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [eval_eq_sum_range' hDegree, div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            have hComm (n : ℕ) : (ζ ^ i) ^ n = (ζ ^ n) ^ i := by
              rw [← pow_mul, ← pow_mul, mul_comm i n]
            rw [mul_assoc, ← div_eq_mul_inv, div_pow, hComm k, hComm j]
          _ = ∑ k ∈ range q, P.coeff k * (∑ i ∈ range q, (ζ ^ k / ζ ^ j) ^ i) := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
          _ = _ := by
            rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hjq)]
            · rw [sum_rootsOfUnity_ratio_pow hζ hq hjq hjq, if_pos rfl]
            · intro k hk hkj
              rw [sum_rootsOfUnity_ratio_pow hζ hq hjq (mem_range.mp hk), if_neg hkj, mul_zero]
      apply NNReal.coe_le_coe.mp
      change ‖P.coeff j‖ ≤ (bound : ℝ)
      have hNorm := congrArg (fun z : K => ‖z‖) hRecover
      change ‖(∑ i ∈ range q, P.eval (ζ ^ i) / (ζ ^ i) ^ j)‖ = ‖P.coeff j * (q : K)‖ at hNorm
      rw [norm_mul, hqNorm, mul_one] at hNorm
      rw [← hNorm]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (NNReal.coe_nonneg _)
      intro i hi
      have hζReal : ‖ζ‖ = 1 := congrArg NNReal.toReal hζNorm
      rw [norm_div, norm_pow, norm_pow, hζReal, one_pow, one_pow, div_one]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ‖P.eval (ζ ^ i)‖₊) hi)
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup (range q)
    ⟨0, Finset.mem_range.mpr hq⟩ (fun i => ‖P.eval (ζ ^ i)‖₊)
  exact ⟨i, mem_range.mp hi, hEq.symm.trans hEqual⟩

theorem nnnorm_eval₂_le_unitGaussNorm {L : Type*}
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    (P : K[X]) {x : L} (hx : ‖x‖₊ ≤ 1) :
    ‖P.eval₂ (algebraMap K L) x‖₊ ≤ gaussNNNorm 1 P := by
  have h := nnnorm_eval_le_unitGaussNorm (P.map (algebraMap K L)) hx
  rwa [eval_map, gaussNNNorm_map_algebraMap] at h

set_option maxHeartbeats 850000 in
/-- Two nonzero polynomials attain their unit Gauss norms at the same point
in a finite extension, by sampling their product at tame roots of unity. -/
theorem exists_finitePadic_eval₂_eq_unitGaussNorm_of_pair
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (T P : K[X]) (hT : T ≠ 0) (hP : P ≠ 0) :
    let q := p * (T * P).natDegree + 1
    let L := PrimitiveRootExtension K q
    letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
    ∃ x : L, ‖x‖₊ = 1 ∧ ‖T.eval₂ (algebraMap K L) x‖₊ = gaussNNNorm 1 T ∧
      ‖P.eval₂ (algebraMap K L) x‖₊ = gaussNNNorm 1 P := by
  let q := p * (T * P).natDegree + 1
  let L := PrimitiveRootExtension K q
  letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
  letI : NormedAlgebra K L := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  letI : IsUltrametricDist L := finitePadicExtension_isUltrametricDist (K := K) (L := L) p
  letI : NormedAlgebra ℚ_[p] L := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L) p
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hp := (Fact.out : p.Prime)
  have hq : 0 < q := Nat.succ_pos _
  have htame : ¬ p ∣ q := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p (T * P).natDegree)).2 h)
  have hqNorm : ‖(q : L)‖ = 1 := by
    have hVal := padicValNat.eq_zero_of_not_dvd htame
    have hNorm := Padic.norm_eq_zpow_neg_valuation
      (Nat.cast_ne_zero.mpr hq.ne' : (q : ℚ_[p]) ≠ 0)
    rw [Padic.valuation_natCast, hVal] at hNorm
    rw [← map_natCast (algebraMap ℚ_[p] L)]
    exact (norm_algebraMap' L (q : ℚ_[p])).trans
      (by simpa only [Nat.cast_zero, neg_zero, zpow_zero] using hNorm)
  have hDegree : (T * P).natDegree < q := by
    change (T * P).natDegree < p * (T * P).natDegree + 1
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_primitiveRootExtension K hq
  let f := algebraMap K L
  obtain ⟨i, _, hi⟩ := exists_pow_eval_eq_unitGaussNorm hζ hqNorm ((T * P).map f)
    (by simpa only [natDegree_map f] using hDegree)
  have hζNorm : ‖ζ‖₊ = 1 :=
    (pow_eq_one_iff_of_nonneg (zero_le ‖ζ‖₊) hq.ne').mp
      (by rw [← nnnorm_pow, hζ.pow_eq_one, nnnorm_one])
  let x := ζ ^ i
  have hx : ‖x‖₊ = 1 := by
    change ‖ζ ^ i‖₊ = 1
    rw [nnnorm_pow, hζNorm, one_pow]
  have hMul : ‖T.eval₂ f x‖₊ * ‖P.eval₂ f x‖₊ = gaussNNNorm 1 T * gaussNNNorm 1 P := by
    rw [eval_map, gaussNNNorm_map_algebraMap, gaussNNNorm_mul zero_lt_one, eval₂_mul, nnnorm_mul] at hi
    exact hi
  have ht := nnnorm_eval₂_le_unitGaussNorm T hx.le
  have hu := nnnorm_eval₂_le_unitGaussNorm P hx.le
  have hTpos : 0 < gaussNNNorm 1 T :=
    pos_iff_ne_zero.mpr (fun h => hT (eq_zero_of_gaussNNNorm_eq_zero zero_lt_one h))
  have hPpos : 0 < gaussNNNorm 1 P :=
    pos_iff_ne_zero.mpr (fun h => hP (eq_zero_of_gaussNNNorm_eq_zero zero_lt_one h))
  refine ⟨x, hx, le_antisymm ht (le_of_not_gt fun h => ?_), le_antisymm hu (le_of_not_gt fun h => ?_)⟩
  · exact (ne_of_lt ((mul_le_mul_of_nonneg_left hu (zero_le _)).trans_lt
      (mul_lt_mul_of_pos_right h hPpos))) hMul
  · exact (ne_of_lt ((mul_le_mul_of_nonneg_right ht (zero_le _)).trans_lt
      (mul_lt_mul_of_pos_left h hTpos))) hMul

end EValuesFactorization
