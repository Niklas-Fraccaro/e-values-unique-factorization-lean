import EValuesFactorization.ChristolRootAverages
import EValuesFactorization.GaussNorm
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! Gauss convergence of the binomial projector on the disk of small exponents. -/

noncomputable section

open Filter Finset IsUltrametricDist Polynomial UniformSpace.Completion
open scoped NNReal Topology

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] in
private theorem gaussNNNorm_X (s : ℝ≥0) : gaussNNNorm s (X : K[X]) = s := by
  have h : (X : K[X]) = monomial 1 1 := (monomial_one_one_eq_X).symm
  rw [h, gaussNNNorm, Polynomial.support_monomial _ (one_ne_zero : (1 : K) ≠ 0)]
  simp

private theorem gaussNNNorm_prod {ι : Type*} {s : ℝ≥0} (hs : 0 < s) (S : Finset ι)
    (P : ι → K[X]) : gaussNNNorm s (∏ j ∈ S, P j) = ∏ j ∈ S, gaussNNNorm s (P j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, map_one, nnnorm_one] using gaussNNNorm_C (K := K) s 1
  | insert j S hj ih => rw [prod_insert hj, prod_insert hj, gaussNNNorm_mul hs, ih]

omit [IsUltrametricDist K] in
private theorem descPochhammer_comp_X_add_C (m n : ℕ) :
    (descPochhammer K n).comp (X + C (m : K)) =
      ∏ j ∈ range n, (X + C ((m : K) - (j : K))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_comp, ih, prod_range_succ, sub_comp, X_comp, natCast_comp]
    simp only [map_sub, map_natCast, add_sub_assoc]

/-- Every complete block of `p` falling factors has a factor divisible in
Gauss norm by `p`, uniformly on the radius-`1/p` residue disk. -/
theorem gaussNNNorm_descPochhammer_shift_le (m n : ℕ) :
    gaussNNNorm ((p : ℝ≥0)⁻¹) ((descPochhammer K n).comp (X + C (m : K))) ≤
      ((p : ℝ≥0)⁻¹) ^ (n / p) := by
  let q : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hp : p.Prime := Fact.out
  have hq : 0 < q := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hNormP : ‖(p : K)‖₊ = q := by
    apply NNReal.coe_injective
    change ‖(p : K)‖ = (p : ℝ)⁻¹
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', padicNormE.norm_p]
  let F (j : ℕ) : K[X] := X + C ((m : K) - (j : K))
  have hNatSub (a b : ℕ) : ‖((a : K) - (b : K))‖₊ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (nnnorm_add_le_max _ _).trans (max_le (nnnorm_natCast_le_one _ _)
      ((nnnorm_neg _).trans_le (nnnorm_natCast_le_one _ _)))
  have hOne (j : ℕ) : gaussNNNorm q (F j) ≤ 1 := by
    refine (gaussNNNorm_add_le_max _ _ _).trans ?_
    rw [gaussNNNorm_X, gaussNNNorm_C]
    exact max_le hq₁ (hNatSub m j)
  let k (i : ℕ) : ℕ := i * p + m % p
  have hk : Function.Injective k := fun i j h =>
    Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_right_cancel h)
  let S := (range (n / p)).image k
  have hS : S ⊆ range n := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    calc
      k i < i * p + p := Nat.add_lt_add_left (Nat.mod_lt m hp.pos) _
      _ = (i + 1) * p := by simp [Nat.add_mul]
      _ ≤ (n / p) * p := Nat.mul_le_mul_right _ (mem_range.mp hi)
      _ ≤ n := Nat.div_mul_le_self _ _
  have hSmall (j : ℕ) (hj : j ∈ S) : gaussNNNorm q (F j) ≤ q := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    have hCast : (m : K) - (k i : K) = (p : K) * (((m / p : ℕ) : K) - (i : K)) := by
      have h := congrArg (fun a : ℕ => (a : K)) (Nat.mod_add_div m p)
      push_cast at h
      unfold k
      push_cast
      linear_combination -h
    refine (gaussNNNorm_add_le_max _ _ _).trans ?_
    rw [gaussNNNorm_X, gaussNNNorm_C, hCast, nnnorm_mul, hNormP]
    exact max_le le_rfl (mul_le_of_le_one_right (zero_le _) (hNatSub _ _))
  change gaussNNNorm q _ ≤ q ^ (n / p)
  rw [descPochhammer_comp_X_add_C, gaussNNNorm_prod hq]
  change (∏ j ∈ range n, gaussNNNorm q (F j)) ≤ _
  calc
    (∏ j ∈ range n, gaussNNNorm q (F j)) ≤ ∏ j ∈ S, gaussNNNorm q (F j) := by
      rw [← sdiff_union_of_subset hS, prod_union sdiff_disjoint]
      exact mul_le_of_le_one_left (zero_le _) (prod_le_one' fun j _ => hOne j)
    _ ≤ ∏ _j ∈ S, q := prod_le_prod' hSmall
    _ = q ^ (n / p) := by rw [prod_const, card_image_of_injective _ hk, card_range]

set_option maxHeartbeats 800000 in
/-- The shifted divided falling series converges as an analytic function of
the exponent on the full residue disk, including at the boundary. -/
theorem summable_christol_residueDisk [CharZero K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    Summable fun n : ℕ =>
      let P : GaussPolynomial K ((p : ℝ≥0)⁻¹) :=
        (descPochhammer K n).comp (X + C (m : K))
      ((ζ - 1) ^ n / (n.factorial : K)) • (P : TateDisk K ((p : ℝ≥0)⁻¹)) := by
  have hp : p.Prime := Fact.out
  let q : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hq : (q : ℝ) < 1 := by
    change (p : ℝ)⁻¹ < 1
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  let P (n : ℕ) : GaussPolynomial K q := (descPochhammer K n).comp (X + C (m : K))
  let F (n : ℕ) : TateDisk K q := ((ζ - 1) ^ n / (n.factorial : K)) • (P n : TateDisk K q)
  change Summable F
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  have hDiv : Tendsto (fun n : ℕ => n / p) atTop atTop := by
    refine tendsto_atTop.2 fun a => (eventually_ge_atTop (a * p)).mono fun n hn => ?_
    exact (Nat.le_div_iff_mul_le hp.pos).2 hn
  have hDecay : Tendsto (fun n : ℕ => (q : ℝ) ^ (n / p)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq).comp hDiv
  refine squeeze_zero (fun n => norm_nonneg (F n)) (fun n => ?_) hDecay
  calc
    ‖F n‖ ≤ ‖((ζ - 1) ^ n / (n.factorial : K))‖ * ‖(P n : TateDisk K q)‖ :=
      norm_smul_le _ _
    _ ≤ ‖(P n : TateDisk K q)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (norm_primitiveRoot_sub_one_pow_div_factorial_le_one hζ n)
    _ ≤ (q : ℝ) ^ (n / p) := by
      rw [norm_coe]
      change (gaussNNNorm q (P n : K[X]) : ℝ) ≤ (q : ℝ) ^ (n / p)
      exact_mod_cast gaussNNNorm_descPochhammer_shift_le (p := p) (K := K) m n

end EValuesFactorization
