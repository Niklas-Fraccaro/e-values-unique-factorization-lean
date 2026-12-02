import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Unbundled.FiniteExtension

/-! Complete nonarchimedean normed fields on finite algebraic extensions. -/

noncomputable section

open scoped NNReal

namespace EValuesFactorization

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1400000 in
/-- On a finite extension of a proper nonarchimedean field, a power-multiplicative
algebra norm is multiplicative. The norm annulus bounds the product of the
norm of a nonzero element and the norm of its inverse. Taking powers makes
that bound independent of the annulus. -/
theorem exists_mulAlgebraNorm_of_finiteDimensional :
    ∃ f : MulAlgebraNorm K L, IsNonarchimedean f := by
  have hna : IsNonarchimedean (norm : K → ℝ) :=
    IsUltrametricDist.norm_add_le_max
  obtain ⟨f, hfPow, hfExt, hfUltra⟩ :=
    exists_nonarchimedean_pow_mul_seminorm_of_finiteDimensional
      (inferInstance : FiniteDimensional K L) hna
  letI : NormedRing L := f.toRingNorm.toNormedRing
  letI : NormedAlgebra K L :=
    { (inferInstance : Algebra K L) with norm_smul_le := fun x y => (f.smul' x y).le }
  letI : ProperSpace L := FiniteDimensional.proper K L
  have hOne : ‖(1 : L)‖ = 1 := by
    change f 1 = 1
    rw [← map_one (algebraMap K L), hfExt, norm_one]
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  have haPos : 0 < ‖a‖ := zero_lt_one.trans ha
  have ha₀ : a ≠ 0 := norm_pos_iff.mp haPos
  let A : Set L := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ ‖a‖}
  have hAclosed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAcompact : IsCompact A :=
    (isCompact_closedBall (0 : L) ‖a‖).of_isClosed_subset hAclosed
      (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hAone : (1 : L) ∈ A := ⟨hOne.ge, hOne.le.trans ha.le⟩
  have hAnz {x : L} (hx : x ∈ A) : x ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le hx.1)
  have hScale (x : L) (hx : x ≠ 0) : ∃ c : K, c ≠ 0 ∧ c • x ∈ A := by
    have hAnn : (1 : ℝ≥0) < ‖a‖₊ := NNReal.coe_lt_coe.mp (by simpa only [NNReal.coe_one] using ha)
    obtain ⟨n, hn⟩ := NNReal.exists_mem_Ico_zpow (y := ‖a‖₊) (nnnorm_ne_zero_iff.mpr hx) hAnn
    have hLower : ‖a‖ ^ n ≤ ‖x‖ := by exact_mod_cast hn.1
    have hUpper : ‖x‖ < ‖a‖ ^ (n + 1) := by exact_mod_cast hn.2
    refine ⟨a ^ (-n), zpow_ne_zero _ ha₀, ?_⟩
    have hNorm : ‖a ^ (-n) • x‖ = ‖x‖ / ‖a‖ ^ n := by
      rw [norm_smul, norm_zpow, zpow_neg, div_eq_mul_inv, mul_comm]
    have hp : 0 < ‖a‖ ^ n := zpow_pos haPos _
    change 1 ≤ ‖a ^ (-n) • x‖ ∧ ‖a ^ (-n) • x‖ ≤ ‖a‖
    rw [hNorm]
    refine ⟨(le_div_iff₀ hp).mpr (by simpa only [one_mul] using hLower), (div_le_iff₀ hp).mpr ?_⟩
    have hs : ‖a‖ ^ (n + 1) = ‖a‖ * ‖a‖ ^ n := by
      rw [zpow_add_one₀ haPos.ne', mul_comm]
    exact hUpper.le.trans_eq hs
  let F (x : L) := ‖x‖ * ‖x⁻¹‖
  have hCont : ContinuousOn F A := by
    intro x hx
    have hInv : ContinuousAt (fun y : L => y⁻¹) x := by
      simpa only [Ring.inverse_eq_inv'] using NormedRing.inverse_continuousAt (Units.mk0 x (hAnz hx))
    exact continuous_norm.continuousAt.continuousWithinAt.mul hInv.norm.continuousWithinAt
  obtain ⟨z, _, hMax⟩ := hAcompact.exists_isMaxOn ⟨1, hAone⟩ hCont
  have hBound (x : L) (hx : x ≠ 0) : F x ≤ F z := by
    obtain ⟨c, hc, hcx⟩ := hScale x hx
    have hInv : (c • x)⁻¹ = c⁻¹ • x⁻¹ := by
      simp [Algebra.smul_def, mul_inv_rev, mul_comm]
    have hF : F (c • x) = F x := by
      change ‖c • x‖ * ‖(c • x)⁻¹‖ = ‖x‖ * ‖x⁻¹‖
      rw [hInv, norm_smul, norm_smul, norm_inv]
      calc
        _ = (‖c‖ * ‖c‖⁻¹) * (‖x‖ * ‖x⁻¹‖) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
    rw [← hF]
    exact hMax hcx
  have hInvProduct (x : L) (hx : x ≠ 0) : F x = 1 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (F z) h
      have hStep := hBound (x ^ (n + 1)) (pow_ne_zero _ hx)
      have hPow (y : L) : ‖y ^ (n + 1)‖ = ‖y‖ ^ (n + 1) :=
        hfPow y (Nat.succ_pos n)
      have hGrowth : F (x ^ (n + 1)) = (F x) ^ (n + 1) := by
        simp only [F, ← inv_pow, hPow, mul_pow]
      rw [hGrowth] at hStep
      exact (not_lt_of_ge hStep) (hn.trans_le (pow_le_pow_right₀ h.le (Nat.le_succ n)))
    · change 1 ≤ ‖x‖ * ‖x⁻¹‖
      simpa only [mul_inv_cancel₀ hx, hOne] using (norm_mul_le x x⁻¹)
  have hMul (x y : L) : f (x * y) = f x * f y := by
    change ‖x * y‖ = ‖x‖ * ‖y‖
    apply le_antisymm (norm_mul_le x y)
    by_cases hy : y = 0
    · simp [hy]
    have hEq : ‖y⁻¹‖ * ‖y‖ = 1 := by rw [mul_comm]; exact hInvProduct y hy
    have hUndo : ‖x‖ ≤ ‖x * y‖ * ‖y⁻¹‖ := by
      simpa only [mul_assoc, mul_inv_cancel₀ hy, mul_one] using norm_mul_le (x * y) y⁻¹
    simpa only [mul_assoc, hEq, mul_one] using mul_le_mul_of_nonneg_right hUndo (norm_nonneg y)
  let g : MulAlgebraNorm K L :=
    { toFun := f
      map_zero' := map_zero f
      map_one' := hOne
      map_mul' := hMul
      add_le' := map_add_le_add f
      neg' := map_neg_eq_map f
      eq_zero_of_map_eq_zero' := f.eq_zero_of_map_eq_zero'
      smul' := f.smul' }
  exact ⟨g, hfUltra⟩

/-- The multiplicative norm on a finite extension, extending the given norm. -/
def finiteExtensionMulAlgebraNorm : MulAlgebraNorm K L :=
  Classical.choose (exists_mulAlgebraNorm_of_finiteDimensional (K := K) (L := L))

private def finiteExtensionAbsoluteValue : AbsoluteValue L ℝ := by
  let f := finiteExtensionMulAlgebraNorm (K := K) (L := L)
  exact {
    toFun := f
    map_mul' := map_mul f
    nonneg' := fun x => apply_nonneg f x
    eq_zero' := fun x => ⟨f.eq_zero_of_map_eq_zero' x, fun h => h.symm ▸ map_zero f⟩
    add_le' := map_add_le_add f }

/-- A nontrivially normed field structure on the original extension field. -/
def finiteExtensionNormedField : NontriviallyNormedField L := by
  let f := finiteExtensionMulAlgebraNorm (K := K) (L := L)
  letI : NormedField L := (finiteExtensionAbsoluteValue (K := K) (L := L)).toNormedField
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  refine ⟨algebraMap K L a, ?_, ?_⟩
  · intro h
    rw [← map_zero (algebraMap K L)] at h
    exact (norm_pos_iff.mp (zero_lt_one.trans ha)) ((algebraMap K L).injective h)
  · change f (algebraMap K L a) ≠ 1
    rw [f.extends_norm]
    exact ha.ne'

/-- The extension is an isometric normed algebra over the coefficient field. -/
def finiteExtensionNormedAlgebra :
    letI := finiteExtensionNormedField (K := K) (L := L)
    NormedAlgebra K L := by
  letI := finiteExtensionNormedField (K := K) (L := L)
  exact { (inferInstance : Algebra K L) with
    norm_smul_le := fun x y => ((finiteExtensionMulAlgebraNorm (K := K) (L := L)).smul' x y).le }

theorem finiteExtension_isUltrametricDist :
    letI := finiteExtensionNormedField (K := K) (L := L)
    IsUltrametricDist L := by
  letI := finiteExtensionNormedField (K := K) (L := L)
  letI := finiteExtensionNormedAlgebra (K := K) (L := L)
  exact IsUltrametricDist.of_normedAlgebra K

theorem finiteExtension_complete :
    letI := finiteExtensionNormedField (K := K) (L := L)
    CompleteSpace L := by
  letI := finiteExtensionNormedField (K := K) (L := L)
  letI := finiteExtensionNormedAlgebra (K := K) (L := L)
  letI : ProperSpace L := FiniteDimensional.proper K L
  infer_instance

end EValuesFactorization
