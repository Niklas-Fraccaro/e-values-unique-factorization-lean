import EValuesFactorization.DworkGaussFactorization
import EValuesFactorization.NormUnitBallDVR
import EValuesFactorization.CompletedGaussPoint
import EValuesFactorization.TateEulerOperatorBounds

/-! The meromorphic unit-disk field with its Gauss norm has the coefficient
value group, so its closed unit ball is a DVR for discrete coefficients. -/

noncomputable section

open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance : Fact (0 < (1 : ℝ≥0)) := ⟨zero_lt_one⟩

private def meromorphicUnitEvaluation : Meromorphic K 1 →+* CompletedGaussField K zero_lt_one :=
  evalMeromorphicAtGauss le_rfl (CompletedGaussField.isGaussPoint (K := K) zero_lt_one)

/-- The norm on meromorphic functions pulled back from the canonical
completed unit Gauss field. -/
def meromorphicUnitGaussAbsoluteValue : AbsoluteValue (Meromorphic K 1) ℝ where
  toFun x := ‖meromorphicUnitEvaluation x‖
  map_mul' x y := by
    rw [(meromorphicUnitEvaluation (K := K)).map_mul]
    exact _root_.norm_mul (meromorphicUnitEvaluation x) (meromorphicUnitEvaluation y)
  nonneg' _ := norm_nonneg _
  eq_zero' x := by rw [norm_eq_zero, map_eq_zero_iff _ (meromorphicUnitEvaluation (K := K)).injective]
  add_le' x y := by
    rw [(meromorphicUnitEvaluation (K := K)).map_add]
    exact norm_add_le (meromorphicUnitEvaluation x) (meromorphicUnitEvaluation y)

/-- The meromorphic unit-disk field carrying its multiplicative Gauss norm. -/
abbrev UnitMeromorphicGaussField (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] := WithAbs (meromorphicUnitGaussAbsoluteValue (K := K))

instance unitMeromorphicGaussField_isUltrametricDist : IsUltrametricDist (UnitMeromorphicGaussField K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    change ‖meromorphicUnitEvaluation (x + y : Meromorphic K 1)‖ ≤
      max ‖meromorphicUnitEvaluation (x : Meromorphic K 1)‖ ‖meromorphicUnitEvaluation (y : Meromorphic K 1)‖
    rw [(meromorphicUnitEvaluation (K := K)).map_add]
    exact IsUltrametricDist.norm_add_le_max _ _

/-- The analytic ring embeds isometrically in the normed meromorphic field. -/
theorem norm_algebraMap_unitMeromorphicGaussField (f : TateDisk K 1) :
    ‖algebraMap (TateDisk K 1) (UnitMeromorphicGaussField K) f‖ = ‖f‖ := by
  change ‖meromorphicUnitEvaluation (algebraMap (TateDisk K 1) (Meromorphic K 1) f)‖ = ‖f‖
  exact norm_evalMeromorphicAtGauss_algebraMap_sameRadius
    (CompletedGaussField.isGaussPoint (K := K) zero_lt_one) f

instance unitMeromorphicGaussField_nontriviallyNormedField : NontriviallyNormedField (UnitMeromorphicGaussField K) where
  non_trivial := by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
    let f : TateDisk K 1 := algebraMap K (TateDisk K 1) a
    refine ⟨algebraMap (TateDisk K 1) (UnitMeromorphicGaussField K) f, ?_⟩
    rw [norm_algebraMap_unitMeromorphicGaussField, show ‖f‖ = ‖a‖ from norm_algebraMap' _ _]
    exact ha

theorem exists_norm_eq_coeffField_unitMeromorphicGaussField (x : UnitMeromorphicGaussField K) :
    ∃ c : K, ‖c‖ = ‖x‖ := by
  obtain ⟨P, Q, _, hx⟩ := IsFractionRing.div_surjective (A := TateDisk K 1) (show Meromorphic K 1 from x)
  obtain ⟨a, ha⟩ := exists_norm_eq_coeffField P
  obtain ⟨b, hb⟩ := exists_norm_eq_coeffField Q
  have he : algebraMap (TateDisk K 1) (UnitMeromorphicGaussField K) P /
      algebraMap (TateDisk K 1) (UnitMeromorphicGaussField K) Q = x := hx
  exact ⟨a / b, by rw [← he, norm_div, norm_div, norm_algebraMap_unitMeromorphicGaussField,
    norm_algebraMap_unitMeromorphicGaussField, ha, hb]⟩

/-- The coefficient uniformizer makes the meromorphic Gauss unit ball
discrete. The matrix adapted over this field remains meromorphic. -/
theorem isDiscreteValuationRing_unitMeromorphicGaussField_of_normGap (π : K) (hπ₀ : π ≠ 0)
    (hπ : ‖π‖ < 1) (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) :
    IsDiscreteValuationRing (normUnitBall (UnitMeromorphicGaussField K)) := by
  let θ := algebraMap (TateDisk K 1) (UnitMeromorphicGaussField K)
  let b := θ (algebraMap K (TateDisk K 1) π)
  have hb : ‖b‖ = ‖π‖ := (norm_algebraMap_unitMeromorphicGaussField _).trans (norm_algebraMap' _ _)
  have hb₀ : b ≠ 0 := norm_ne_zero_iff.mp (hb ▸ norm_ne_zero_iff.mpr hπ₀)
  apply isDiscreteValuationRing_normUnitBall_of_normGap b hb₀ (hb.trans_lt hπ)
  intro x hx
  obtain ⟨c, hc⟩ := exists_norm_eq_coeffField_unitMeromorphicGaussField x
  rw [← hc, hb]
  exact hGap c (hc.trans_lt hx)

local notation "F" => UnitMeromorphicGaussField K
local notation "A₁" => TateDisk K 1

/-- The Euler derivative over the normed meromorphic unit-disk field. -/
def unitMeromorphicGaussEulerDerivation : Derivation K F F :=
  (show F from meromorphicX (K := K) (r := 1)) •
    (show Derivation K F F from meromorphicDerivation (K := K) (r := 1))

@[simp] theorem unitMeromorphicGaussEulerDerivation_algebraMap (f : A₁) :
    unitMeromorphicGaussEulerDerivation (algebraMap A₁ F f) = algebraMap A₁ F (euler f) := by
  change algebraMap A₁ (Meromorphic K 1) (coordinate 1) *
    meromorphicDerivation (algebraMap A₁ (Meromorphic K 1) f) =
      algebraMap A₁ (Meromorphic K 1) (coordinate 1 * derivative f)
  rw [meromorphicDerivation_algebraMap, map_mul]

/-- The Euler derivation on the meromorphic unit Gauss field is contractive.
The quotient rule transfers the analytic bound to arbitrary fractions. -/
theorem norm_unitMeromorphicGaussEulerDerivation_le (x : F) :
    ‖unitMeromorphicGaussEulerDerivation x‖ ≤ ‖x‖ := by
  let θ := algebraMap A₁ F
  let δ : Derivation K F F := unitMeromorphicGaussEulerDerivation
  have hAnalytic (f : A₁) : ‖δ (θ f)‖ ≤ ‖θ f‖ := by
    change ‖unitMeromorphicGaussEulerDerivation (algebraMap A₁ F f)‖ ≤ ‖algebraMap A₁ F f‖
    rw [unitMeromorphicGaussEulerDerivation_algebraMap, norm_algebraMap_unitMeromorphicGaussField,
      norm_algebraMap_unitMeromorphicGaussField]
    exact norm_euler_le f
  obtain ⟨P, Q, hQ, hx⟩ := IsFractionRing.div_surjective (A := A₁) (show Meromorphic K 1 from x)
  let a := θ P
  let b := θ Q
  have he : a / b = x := hx
  have hb : b ≠ 0 := by
    change algebraMap A₁ (Meromorphic K 1) Q ≠ 0
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hB := norm_ne_zero_iff.mpr hb
  have hSub : ‖b * δ a - a * δ b‖ ≤ ‖a‖ * ‖b‖ := by
    have h₁ : ‖b * δ a‖ ≤ ‖a‖ * ‖b‖ := by
      rw [_root_.norm_mul, mul_comm ‖a‖ ‖b‖]
      exact mul_le_mul_of_nonneg_left (hAnalytic P) (norm_nonneg _)
    have h₂ : ‖a * δ b‖ ≤ ‖a‖ * ‖b‖ := by
      rw [_root_.norm_mul]
      exact mul_le_mul_of_nonneg_left (hAnalytic Q) (norm_nonneg _)
    have hUltra := IsUltrametricDist.norm_add_le_max (b * δ a) (-(a * δ b))
    rw [norm_neg] at hUltra
    rw [sub_eq_add_neg]
    exact hUltra.trans (max_le h₁ h₂)
  change ‖δ x‖ ≤ ‖x‖
  rw [← he, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, _root_.norm_mul, norm_pow, norm_inv]
  calc
    _ ≤ ‖b‖⁻¹ ^ 2 * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left hSub (sq_nonneg _)
    _ = ‖a / b‖ := by
      rw [norm_div]
      field_simp [hB]
      ring

end EValuesFactorization.TateDisk
