import EValuesFactorization.FormalPowerSeriesRoot
import EValuesFactorization.TateDiskUnits
import Mathlib.RingTheory.PowerSeries.PiTopology

/-! The embedding of a fixed-radius Tate disk into formal Taylor series. -/

noncomputable section

open scoped PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization.TateDisk

open Polynomial UniformSpace.Completion IsUltrametricDist NNReal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable (r : ℝ≥0) [Fact (0 < r)]

private theorem polynomial_weighted_coeff_le (p : GaussPolynomial K r) (n : ℕ) :
    ‖(p : K[X]).coeff n‖ * (r : ℝ) ^ n ≤ ‖p‖ := by
  change ‖(p : K[X]).coeff n‖ * (r : ℝ) ^ n ≤ (gaussNNNorm r (p : K[X]) : ℝ)
  exact_mod_cast gaussNNNorm_coeff_le r (p : K[X]) n

private theorem polynomialCoeff_lipschitz (n : ℕ) :
    LipschitzWith ((r ^ n)⁻¹) (fun p : GaussPolynomial K r => (p : K[X]).coeff n) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, ← Polynomial.coeff_sub, dist_eq_norm, NNReal.coe_inv, NNReal.coe_pow,
    mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (NNReal.coe_pos.mpr Fact.out) n)).mpr
    (polynomial_weighted_coeff_le r (p - q) n)

private def polynomialTaylor : GaussPolynomial K r →+* K⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom

private theorem polynomialTaylor_continuous : Continuous (polynomialTaylor (K := K) r) := by
  apply UniformContinuous.continuous
  apply uniformContinuous_pi.mpr
  intro d
  change UniformContinuous (fun p => MvPowerSeries.coeff K d (polynomialTaylor r p))
  rw [← PowerSeries.coeff_def (R := K) (show d () = d () from rfl)]
  have hCoeff : (fun p : GaussPolynomial K r => PowerSeries.coeff K (d ()) (polynomialTaylor r p)) =
      (fun p => (p : K[X]).coeff (d ())) :=
    funext fun p => Polynomial.coeff_coe (p : K[X]) (d ())
  rw [hCoeff]
  exact (polynomialCoeff_lipschitz (K := K) r (d ())).uniformContinuous

variable [CompleteSpace K]

/-- Taylor expansion extends polynomial coefficients to the completed disk. -/
def taylor : TateDisk K r →+* K⟦X⟧ :=
  extensionHom (polynomialTaylor r) (polynomialTaylor_continuous r)

theorem continuous_taylor : Continuous (taylor (K := K) r) :=
  continuous_extension

@[simp] theorem taylor_coe (p : GaussPolynomial K r) :
    taylor r (p : TateDisk K r) = Polynomial.toPowerSeries (p : K[X]) :=
  extensionHom_coe _ _ p

@[simp] theorem coeff_taylor_coe (p : GaussPolynomial K r) (n : ℕ) :
    PowerSeries.coeff K n (taylor r (p : TateDisk K r)) = (p : K[X]).coeff n := by
  rw [taylor_coe]
  exact Polynomial.coeff_coe (p : K[X]) n

@[simp] theorem taylor_algebraMap (c : K) :
    taylor r (algebraMap K (TateDisk K r) c) = PowerSeries.C K c := by
  let p : GaussPolynomial K r := Polynomial.C c
  change taylor r (p : TateDisk K r) = PowerSeries.C K c
  rw [taylor_coe]
  exact Polynomial.coe_C c

/-- Each Taylor coefficient satisfies the weighted Gauss bound at the disk radius. -/
theorem weighted_taylor_coeff_le (a : TateDisk K r) (n : ℕ) :
    ‖PowerSeries.coeff K n (taylor r a)‖ * (r : ℝ) ^ n ≤ ‖a‖ := by
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (((PowerSeries.WithPiTopology.continuous_coeff K n).comp
      (continuous_taylor r)).norm.mul continuous_const) continuous_norm
  | ih p =>
    rw [coeff_taylor_coe, norm_coe]
    exact polynomial_weighted_coeff_le r p n

/-- The Taylor coefficients determine an element of the completed Tate disk. -/
theorem taylor_injective : Function.Injective (taylor (K := K) r) := by
  have zero_of_taylor_zero (a : TateDisk K r) (ha : taylor r a = 0) : a = 0 := by
    by_contra h
    obtain ⟨p, hp⟩ := (denseRange_coe : DenseRange
      (fun p : GaussPolynomial K r => (p : TateDisk K r))).exists_dist_lt a (norm_pos_iff.mpr h)
    rw [dist_eq_norm] at hp
    have hBound : ‖(p : TateDisk K r)‖ ≤ ‖a - (p : TateDisk K r)‖ := by
      rw [norm_coe]
      change (gaussNNNorm r (p : K[X]) : ℝ) ≤ ‖a - (p : TateDisk K r)‖
      have hCoeff : gaussNNNorm r (p : K[X]) ≤ ‖a - (p : TateDisk K r)‖₊ := by
        apply Finset.sup_le
        intro j _
        have hj := weighted_taylor_coeff_le r (a - (p : TateDisk K r)) j
        rw [map_sub, ha, zero_sub, map_neg, norm_neg, coeff_taylor_coe] at hj
        exact_mod_cast hj
      exact_mod_cast hCoeff
    apply (not_lt_of_ge ?_) hp
    calc
      ‖a‖ = ‖(a - (p : TateDisk K r)) + (p : TateDisk K r)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a - (p : TateDisk K r)‖ ‖(p : TateDisk K r)‖ := norm_add_le_max _ _
      _ = ‖a - (p : TateDisk K r)‖ := max_eq_left hBound
  intro a b h
  exact sub_eq_zero.mp (zero_of_taylor_zero (a - b) (by rw [map_sub, h, sub_self]))

/-- Evaluation at the center is the constant Taylor coefficient. -/
@[simp] theorem constantCoeff_taylor (a : TateDisk K r) :
    PowerSeries.constantCoeff K (taylor r a) = evalAtZero r a := by
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((PowerSeries.WithPiTopology.continuous_constantCoeff K).comp
      (continuous_taylor r)) continuous_extension
  | ih p =>
    rw [evalAtZero_coe, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor_coe]

section PowerCover

variable (m : ℕ) [Fact (0 < r ^ m)]

/-- Under the power cover, the Taylor coefficient of degree \(j\) comes from
degree \(j/m\) downstairs when \(m\) divides \(j\). -/
theorem coeff_taylor_expand (hm : 0 < m) (a : TateDisk K (r ^ m)) (j : ℕ) :
    PowerSeries.coeff K j (taylor r (expand K r m hm a)) =
      if m ∣ j then PowerSeries.coeff K (j / m) (taylor (r ^ m) a) else 0 := by
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · exact (PowerSeries.WithPiTopology.continuous_coeff K j).comp
        ((continuous_taylor r).comp (expand_isometry K r m hm).continuous)
    · by_cases h : m ∣ j
      · simp only [if_pos h]
        exact (PowerSeries.WithPiTopology.continuous_coeff K (j / m)).comp
          (continuous_taylor (r ^ m))
      · simp only [if_neg h]
        exact continuous_const
  | ih p =>
    have he : expand K r m hm (p : TateDisk K (r ^ m)) =
        (polynomialExpand K r m p : TateDisk K r) := by
      unfold expand UniformSpace.Completion.mapRingHom
      exact extensionHom_coe _ _ p
    simp only [he, coeff_taylor_coe]
    exact Polynomial.coeff_expand hm (p : K[X]) j

/-- Taylor expansion commutes with substituting the positive power of the coordinate. -/
theorem taylor_expand (hm : 0 < m) (a : TateDisk K (r ^ m)) :
    taylor r (expand K r m hm a) =
      PowerSeries.mk fun j =>
        if m ∣ j then PowerSeries.coeff K (j / m) (taylor (r ^ m) a) else 0 := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_mk]
  exact coeff_taylor_expand r m hm a j

end PowerCover

/-- On the fixed analytic disk, a root normalized by its value at the center
has the Taylor expansion of the formal root with that constant. -/
theorem taylor_eq_formalPowerSeriesRoot {L : Type*} [Field L] (ι : L →+* K)
    {m : ℕ} {c : L} (f : L⟦X⟧) (hm : (m : L) ≠ 0) (hc : c ≠ 0)
    (hf : PowerSeries.constantCoeff L f = c ^ m)
    {u v : TateDisk K r} (hv : v ^ m = u) (hu : taylor r u = PowerSeries.map ι f)
    (hv₀ : evalAtZero r v = ι c) :
    taylor r v = PowerSeries.map ι (formalPowerSeriesRoot f hm hc hf) :=
  taylor_eq_map_formalPowerSeriesRoot ι (taylor r) f hm hc hf hv hu
    ((constantCoeff_taylor r v).trans hv₀)

/-- Multiplying an analytic root by an appropriate constant root of unity
selects the desired formal branch on the same disk. -/
theorem exists_rootOfUnity_normalization_for_taylor {L : Type*} [Field L] (ι : L →+* K)
    {m : ℕ} {c : L} (f : L⟦X⟧) (hm : (m : L) ≠ 0) (hc : c ≠ 0)
    (hf : PowerSeries.constantCoeff L f = c ^ m)
    {u v : TateDisk K r} (hv : v ^ m = u) (hu : taylor r u = PowerSeries.map ι f) :
    ∃ z : K, z ^ m = 1 ∧
      let w := algebraMap K (TateDisk K r) z * v
      w ^ m = u ∧ evalAtZero r w = ι c ∧
        taylor r w = PowerSeries.map ι (formalPowerSeriesRoot f hm hc hf) := by
  obtain ⟨z, hz, hTaylor⟩ := exists_rootOfUnity_mul_map_formalPowerSeriesRoot ι f hm hc hf
    (taylor r v) (by rw [← map_pow, hv, hu])
  have hm0 : m ≠ 0 := fun h => hm (by simp [h])
  have hzNe : z ≠ 0 := by
    intro h
    rw [h, zero_pow hm0] at hz
    exact zero_ne_one hz
  have hzInv : (z⁻¹) ^ m = 1 := by rw [inv_pow, hz, inv_one]
  let w := algebraMap K (TateDisk K r) (z⁻¹) * v
  have hwTaylor : taylor r w = PowerSeries.map ι (formalPowerSeriesRoot f hm hc hf) := by
    rw [show w = algebraMap K (TateDisk K r) (z⁻¹) * v from rfl, map_mul, taylor_algebraMap,
      hTaylor, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hzNe, map_one, one_mul]
  refine ⟨z⁻¹, hzInv, ?_, ?_, hwTaylor⟩
  · rw [mul_pow, ← map_pow, hzInv, map_one, one_mul, hv]
  · change evalAtZero r w = ι c
    rw [← constantCoeff_taylor r, hwTaylor]
    change ι (PowerSeries.constantCoeff L (formalPowerSeriesRoot f hm hc hf)) = ι c
    rw [(formalPowerSeriesRoot_spec f hm hc hf).2]

end EValuesFactorization.TateDisk
