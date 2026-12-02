import EValuesFactorization.NormedFieldResidue
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! The norm gap gives the unit-ball ring its discrete valuation structure. -/

namespace EValuesFactorization

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem isUnit_normUnitBall_iff_norm_eq_one (a : normUnitBall K) :
    IsUnit a ↔ ‖(a : K)‖ = 1 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have hProd : (a : K) * (b : K) = 1 := congrArg Subtype.val hb
    have hNorm : ‖(a : K)‖ * ‖(b : K)‖ = 1 := by rw [← norm_mul, hProd, norm_one]
    apply le_antisymm a.property
    calc
      1 = ‖(a : K)‖ * ‖(b : K)‖ := hNorm.symm
      _ ≤ ‖(a : K)‖ * 1 := mul_le_mul_of_nonneg_left b.property (norm_nonneg _)
      _ = _ := mul_one _
  · intro h
    have ha : (a : K) ≠ 0 := by intro he; simp [he] at h
    let b : normUnitBall K := ⟨(a : K)⁻¹, by change ‖(a : K)⁻¹‖ ≤ 1; rw [norm_inv, h, inv_one]⟩
    exact isUnit_of_mul_eq_one _ b (Subtype.ext (mul_inv_cancel₀ ha))

/-- A nonzero element of maximal norm below one generates the discrete
valuation of the coefficient unit ball. -/
theorem isDiscreteValuationRing_normUnitBall_of_normGap (π : K) (hπ₀ : π ≠ 0)
    (hπ : ‖π‖ < 1) (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) :
    IsDiscreteValuationRing (normUnitBall K) := by
  let u : normUnitBall K := ⟨π, hπ.le⟩
  have hPos : 0 < ‖π‖ := norm_pos_iff.mpr hπ₀
  have hIrr : Irreducible u := by
    refine ⟨fun h => hπ.ne ((isUnit_normUnitBall_iff_norm_eq_one _).mp h), ?_⟩
    intro a b hab
    by_contra! h
    have ha := hGap (a : K) (lt_of_le_of_ne a.property fun he => h.1 ((isUnit_normUnitBall_iff_norm_eq_one _).mpr he))
    have hb := hGap (b : K) (lt_of_le_of_ne b.property fun he => h.2 ((isUnit_normUnitBall_iff_norm_eq_one _).mpr he))
    have he : π = (a : K) * (b : K) := congrArg Subtype.val hab
    have hProd : ‖π‖ ≤ ‖π‖ * ‖π‖ := by
      conv_lhs => rw [he, norm_mul]
      exact mul_le_mul ha hb (norm_nonneg _) hPos.le
    exact (not_lt_of_ge hProd) (by nlinarith)
  have hFactor (n : ℕ) (a : normUnitBall K) (ha : ‖π‖ ^ n < ‖(a : K)‖) :
      ∃ m : ℕ, Associated (u ^ m) a := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero] at ha
      exact (not_lt_of_ge a.property ha).elim
    | succ n ih =>
      by_cases h : ‖(a : K)‖ = 1
      · exact ⟨0, by rw [pow_zero]; exact ((associated_one_iff_isUnit).mpr
          ((isUnit_normUnitBall_iff_norm_eq_one _).mpr h)).symm⟩
      · obtain ⟨b, hb⟩ := normUnitBall_dvd_of_norm_le norm_mul (π := u) (isUnit_iff_ne_zero.mpr hπ₀) a
          (hGap (a : K) (lt_of_le_of_ne a.property h))
        have hField : (a : K) = π * (b : K) := congrArg Subtype.val hb
        rw [hField, norm_mul, pow_succ', mul_lt_mul_left hPos] at ha
        obtain ⟨m, hm⟩ := ih b ha
        refine ⟨m + 1, ?_⟩
        rw [pow_succ', hb]
        obtain ⟨v, hv⟩ := hm
        exact ⟨v, by rw [mul_assoc, hv]⟩
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨u, hIrr, ?_⟩
  intro a ha
  have hVal : (a : K) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hVal) hπ
  exact hFactor n a hn

theorem normUnitBall_maximalIdeal_eq [IsLocalRing (normUnitBall K)] :
    IsLocalRing.maximalIdeal (normUnitBall K) = normResidueIdeal K :=
  (IsLocalRing.eq_maximalIdeal (normResidueIdeal_isMaximal (K := K))).symm

end EValuesFactorization
