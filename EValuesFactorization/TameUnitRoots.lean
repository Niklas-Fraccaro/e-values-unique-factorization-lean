import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Henselian
import Mathlib.Topology.MetricSpace.Contracting

/-! Roots of tame degree for the principal-unit factor in Proposition 7. -/

namespace EValuesFactorization

open Polynomial

/-- A principal unit in a Henselian pair has a principal `n`th root if
`n` is invertible modulo the Henselian ideal. -/
theorem exists_principalUnit_root_of_henselian {R : Type*} [CommRing R]
    (I : Ideal R) [HenselianRing R I] {n : ℕ} (hn : 0 < n)
    (hnI : IsUnit (n : R ⧸ I)) {h : R} (hh : h ∈ I) :
    ∃ u : R, IsUnit u ∧ u ^ n = 1 + h ∧ u - 1 ∈ I := by
  let f : R[X] := X ^ n - C (1 + h)
  have hm : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hf₁ : f.eval 1 ∈ I := by
    simpa [f] using I.neg_mem hh
  have hd₁ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 1)) := by
    simpa [f, derivative_X_pow] using hnI
  obtain ⟨u, hu, huI⟩ := HenselianRing.is_henselian f hm 1 hf₁ hd₁
  have hUnit := Ideal.isUnit_of_sub_one_mem_jacobson_bot u
    (HenselianRing.jac (R := R) (I := I) huI)
  exact ⟨u, hUnit, sub_eq_zero.mp (by simpa [f, IsRoot] using hu), huI⟩

section Ultrametric

open IsUltrametricDist

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]

private theorem norm_le_one_of_sub_one_le {r : ℝ} (hr : r ≤ 1) {x : R}
    (hx : ‖x - 1‖ ≤ r) : ‖x‖ ≤ 1 := calc
  ‖x‖ = ‖(x - 1) + 1‖ := by rw [sub_add_cancel]
  _ ≤ max ‖x - 1‖ 1 := norm_add_one_le_max_norm_one _
  _ ≤ 1 := max_le (hx.trans hr) le_rfl

private theorem norm_pow_sub_one_le_of_sub_one_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {x : R} (hx : ‖x - 1‖ ≤ r) (n : ℕ) : ‖x ^ n - 1‖ ≤ r := by
  have hxn := norm_le_one_of_sub_one_le hr' hx
  induction n with
  | zero => simpa using hr
  | succ n ih =>
      rw [pow_succ, show x ^ n * x - 1 = x * (x ^ n - 1) + (x - 1) by ring]
      apply (norm_add_le_max _ _).trans
      apply max_le _ hx
      calc
        ‖x * (x ^ n - 1)‖ ≤ ‖x‖ * ‖x ^ n - 1‖ := norm_mul_le _ _
        _ ≤ 1 * r := mul_le_mul hxn ih (norm_nonneg _) zero_le_one
        _ = r := one_mul r

private theorem norm_pow_difference_error_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {x y : R} (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) (n : ℕ) :
    ‖x ^ n - y ^ n - (n : R) * (x - y)‖ ≤ r * ‖x - y‖ := by
  have hxn := norm_le_one_of_sub_one_le hr' hx
  induction n with
  | zero => simpa using mul_nonneg hr (norm_nonneg (x - y))
  | succ n ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ]
      rw [show x ^ n * x - y ^ n * y - ((n : R) + 1) * (x - y) =
        x * (x ^ n - y ^ n - (n : R) * (x - y)) +
          (x - y) * ((x - 1) * (n : R) + (y ^ n - 1)) by ring]
      have hTerm : ‖(x - 1) * (n : R) + (y ^ n - 1)‖ ≤ r := by
        apply (norm_add_le_max _ _).trans
        apply max_le _ (norm_pow_sub_one_le_of_sub_one_le hr hr' hy n)
        calc
          ‖(x - 1) * (n : R)‖ ≤ ‖x - 1‖ * ‖(n : R)‖ := norm_mul_le _ _
          _ ≤ r * 1 := mul_le_mul hx (norm_natCast_le_one R n) (norm_nonneg _) hr
          _ = r := mul_one r
      apply (norm_add_le_max _ _).trans
      apply max_le
      · exact (norm_mul_le _ _).trans (by
          simpa only [one_mul] using mul_le_mul hxn ih (norm_nonneg _) zero_le_one)
      · exact (norm_mul_le _ _).trans (by
          rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hTerm (norm_nonneg _))

/-- A principal unit of size less than one has its tame root in the same
complete ultrametric normed ring. The distance of the root from one is bounded
by the distance of the given unit from one. -/
theorem exists_principalUnit_root_of_ultrametric [CompleteSpace R]
    {n : ℕ} {v h : R} (hv : v * (n : R) = 1) (hvNorm : ‖v‖ ≤ 1) (hh : ‖h‖ < 1) :
    ∃ u : R, IsUnit u ∧ u ^ n = 1 + h ∧ ‖u - 1‖ ≤ ‖h‖ := by
  let r := ‖h‖
  have hr : 0 ≤ r := norm_nonneg h
  let F (x : R) := x + v * (1 + h - x ^ n)
  have hContract {x y : R} (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) :
      ‖F x - F y‖ ≤ r * ‖x - y‖ := by
    have heq : F x - F y = -v * (x ^ n - y ^ n - (n : R) * (x - y)) := by
      simp only [F, neg_mul, mul_sub, ← mul_assoc, hv, one_mul]
      ring
    rw [heq]
    apply (norm_mul_le _ _).trans
    rw [norm_neg]
    simpa only [one_mul] using mul_le_mul hvNorm
      (norm_pow_difference_error_le hr hh.le hx hy n) (norm_nonneg _) zero_le_one
  have hF₁ : ‖F 1 - 1‖ ≤ r := by
    have hEq : F 1 - 1 = v * h := by simp [F]
    rw [hEq]
    exact (norm_mul_le _ _).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hvNorm hr))
  let B := Metric.closedBall (1 : R) r
  have hB (x : B) : ‖(x : R) - 1‖ ≤ r := by
    have hb := x.property
    change dist (x : R) 1 ≤ r at hb
    rwa [dist_eq_norm] at hb
  have hMaps (x : B) : F x ∈ B := by
    have hx := hB x
    change dist (F x) 1 ≤ r
    rw [dist_eq_norm, show F x - 1 = (F x - F 1) + (F 1 - 1) by abel]
    apply (norm_add_le_max _ _).trans
    apply max_le _ hF₁
    apply (hContract hx (by simpa using hr)).trans
    exact mul_le_of_le_one_right hr (hx.trans hh.le)
  let G : B → B := fun x => ⟨F x, hMaps x⟩
  letI : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty B := ⟨⟨1, Metric.mem_closedBall_self hr⟩⟩
  have hG : ContractingWith ‖h‖₊ G := by
    refine ⟨hh, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x) (F y) ≤ r * dist (x : R) y
    simpa only [dist_eq_norm] using hContract (hB x) (hB y)
  let x := hG.fixedPoint G
  have hFix : F x = (x : R) := congrArg Subtype.val hG.fixedPoint_isFixedPt
  have hx := hB x
  have hZero : v * (1 + h - (x : R) ^ n) = 0 :=
    add_left_cancel (hFix.trans (add_zero (x : R)).symm)
  have hRoot : (x : R) ^ n = 1 + h := by
    have he := congrArg ((n : R) * ·) hZero
    change (n : R) * (v * (1 + h - (x : R) ^ n)) = (n : R) * 0 at he
    rw [← mul_assoc, mul_comm (n : R) v, hv, one_mul, mul_zero, sub_eq_zero] at he
    exact he.symm
  have hClose : ‖1 - (x : R)‖ < 1 := by rw [norm_sub_rev]; exact hx.trans_lt hh
  have hUnit : IsUnit (x : R) := ⟨Units.oneSub _ hClose, by rw [Units.val_oneSub, sub_sub_cancel]⟩
  exact ⟨x, hUnit, hRoot, hx⟩

/-- Over a complete ultrametric algebra over `ℚ_[p]`, the hypothesis that
the degree is prime to `p` supplies the bounded inverse needed for the root. -/
theorem exists_principalUnit_root_of_padic [CompleteSpace R]
    {p n : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] R] (hn : ¬ p ∣ n)
    {h : R} (hh : ‖h‖ < 1) : ∃ u : R, IsUnit u ∧ u ^ n = 1 + h ∧ ‖u - 1‖ ≤ ‖h‖ := by
  have hNorm : ‖(n : ℚ_[p])‖ = 1 := by
    apply le_antisymm (by simpa using padicNormE.norm_int_le_one (p := p) (n : ℤ))
    apply le_of_not_gt
    intro hnlt
    apply hn
    exact Int.natCast_dvd_natCast.mp ((padicNormE.norm_int_lt_one_iff_dvd (p := p) (n : ℤ)).mp
      (by simpa using hnlt))
  have hnz : (n : ℚ_[p]) ≠ 0 := by intro he; rw [he, norm_zero] at hNorm; exact zero_ne_one hNorm
  let v := algebraMap ℚ_[p] R (n : ℚ_[p])⁻¹
  have hInv : v * (n : R) = 1 := by
    rw [show v = algebraMap ℚ_[p] R (n : ℚ_[p])⁻¹ from rfl,
      ← map_natCast (algebraMap ℚ_[p] R) n, ← map_mul, inv_mul_cancel₀ hnz, map_one]
  have hvNorm : ‖v‖ ≤ 1 := by
    change ‖algebraMap ℚ_[p] R (n : ℚ_[p])⁻¹‖ ≤ 1
    rw [norm_algebraMap', norm_inv, hNorm, inv_one]
  exact exists_principalUnit_root_of_ultrametric hInv hvNorm hh

end Ultrametric

end EValuesFactorization
