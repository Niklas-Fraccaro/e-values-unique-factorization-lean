import EValuesFactorization.ChristolPadicBinomial

/-! The factorial-normalized scalar coefficient sum in the Frobenius projector. -/

noncomputable section

open Finset

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [CharZero K] [CompleteSpace K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
  [IsBoundedSMul ℤ_[p] K] in
/-- The Mahler evaluation after scalar extension is the falling product
divided by the factorial, exactly as normalized in the divided connection. -/
theorem algebraMap_mahler_eq_descPochhammer_div (x : ℤ_[p]) (n : ℕ) :
    algebraMap ℤ_[p] K (mahler n x) =
      (descPochhammer K n).eval (algebraMap ℤ_[p] K x) / (n.factorial : K) := by
  have hEval (k : ℕ) :
      algebraMap ℤ_[p] K ((descPochhammer ℤ k).smeval x) =
        (descPochhammer K k).eval (algebraMap ℤ_[p] K x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul,
        mul_one, map_mul, map_sub, map_natCast, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, ih]
  have hChoose := congrArg (algebraMap ℤ_[p] K) (Ring.descPochhammer_eq_factorial_smul_choose x n)
  rw [hEval, map_nsmul, nsmul_eq_mul, ← mahler_apply] at hChoose
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mpr
  rw [mul_comm, ← hChoose]

/-- Averaging the factorial-divided scalar falling products retains
precisely the modes divisible by the residue characteristic. -/
theorem average_tsum_descPochhammer_primitiveRoot_sub_one {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (x : ℤ_[p]) (m : ℕ) :
    (p : K)⁻¹ * (∑ i ∈ range p, ∑' n, ((ζ ^ i - 1) ^ n / (n.factorial : K)) *
      (descPochhammer K n).eval (algebraMap ℤ_[p] K ((p : ℤ_[p]) * x + (m : ℤ_[p])))) =
      if p ∣ m then 1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [← average_primitiveRoot_pow hζ hp.pos m]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  by_cases h : i = 0
  · subst i
    simp only [pow_zero, one_pow, sub_self]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (mem_range.mp hi)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd))).symm
    rw [← tsum_mahler_primitiveRoot_sub_one (hζ.pow_of_coprime i hcop) x m]
    apply tsum_congr
    intro n
    rw [Algebra.smul_def, algebraMap_mahler_eq_descPochhammer_div]
    ring

end EValuesFactorization
