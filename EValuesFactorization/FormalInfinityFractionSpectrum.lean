import EValuesFactorization.FormalLogFrameUnit
import EValuesFactorization.FormalPhaseDifferential
import ReciprocalFourierIndicialBridge

/-! The formal Laurent-log fraction field has no nonzero linear exponential phases. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

local notation "L" => LaurentSeries K
local notation "P" => Polynomial L
local notation "E" => RatFunc L
local notation "e" => (algebraMap P E)

local instance (priority := 2500) infinityFractionPolynomialModule : Module P P := Semiring.toModule
local instance (priority := 2500) infinityFractionPolynomialGroundModule : Module K P := Algebra.toModule
local instance (priority := 2500) infinityFractionLaurentModule : Module L L := Semiring.toModule

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

omit [CharZero K] in
private theorem formalLaurentLogDerivation_natDegree_le (q : ℕ) (p : P) :
    (formalLaurentLogDerivation q p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h₀ : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt hi
  have h₁ : p.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  change (algebraMap K P ((q : K)⁻¹) * logPolynomialEuler (q : K) p).coeff i = 0
  simp only [Polynomial.algebraMap_apply, coeff_C_mul, logPolynomialEuler, Polynomial.coeff_add, coefficientEuler_coeff,
    coeff_derivative, h₀, h₁, map_zero, mul_zero, zero_add, zero_mul, add_zero]
  rw [← laurentEulerDerivation_apply, map_zero, mul_zero]

omit [CharZero K] in
private theorem formalLaurentLogDerivation_coeff_natDegree (q : ℕ) (p : P) :
    (formalLaurentLogDerivation q p).coeff p.natDegree =
      algebraMap K L ((q : K)⁻¹) * laurentEuler p.leadingCoeff := by
  have h₁ : p.coeff (p.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  change (algebraMap K P ((q : K)⁻¹) * logPolynomialEuler (q : K) p).coeff p.natDegree = _
  simp only [Polynomial.algebraMap_apply, coeff_C_mul, logPolynomialEuler, Polynomial.coeff_add, coefficientEuler_coeff,
    coeff_derivative, h₁, mul_zero, zero_mul, add_zero, coeff_natDegree]

omit [CharZero K] in
private theorem laurentEuler_ne_pole_eigen (q : ℕ) (hq : 0 < q) (u : L) (hu : u ≠ 0)
    (slope : K) (hSlope : slope ≠ 0) :
    algebraMap K L ((q : K)⁻¹) * laurentEuler u ≠ single (-(q : ℤ)) slope * u := by
  intro h
  have hCoeff := congrArg (fun y : L => y.coeff (u.order - q)) h
  dsimp only at hCoeff
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, show u.order - q = (u.order - q) + 0 by omega,
    coeff_single_mul_add, laurentEuler_coeff, add_zero] at hCoeff
  have hZero : u.coeff (u.order - q) = 0 := by
    apply coeff_eq_zero_of_lt_orderTop
    rw [← order_eq_orderTop_of_ne hu]
    exact_mod_cast (show u.order - (q : ℤ) < u.order by omega)
  rw [hZero, mul_zero, mul_zero, show u.order - (q : ℤ) = u.order + -(q : ℤ) by omega,
    coeff_single_mul_add] at hCoeff
  exact (mul_ne_zero hSlope (coeff_order_ne_zero hu)) hCoeff.symm

/-- A nonzero rational expression in the formal logarithm cannot have an
Euler logarithmic derivative with a nonzero inverse-coordinate monomial. -/
theorem formalAmbientDerivation_ne_negativeMonomial_eigen (q : ℕ) (hq : 0 < q)
    (f : E) (hf : f ≠ 0) (slope : K) (hSlope : slope ≠ 0) :
    formalAmbientDerivation q hq.ne' f ≠ e (C (single (-(q : ℤ)) slope)) * f := by
  intro h
  let U := f.num
  let V := f.denom
  let c := single (-(q : ℤ)) slope
  let D := formalLaurentLogDerivation (k := K) q
  let Δ := formalAmbientDerivation (k := K) q hq.ne'
  let ρ := algebraMap K L ((q : K)⁻¹)
  have hU : U ≠ 0 := RatFunc.num_ne_zero hf
  have hV : V ≠ 0 := RatFunc.denom_ne_zero f
  have hV' : e V ≠ 0 := RatFunc.algebraMap_ne_zero hV
  have hFrac : e U / e V = f := RatFunc.num_div_denom f
  have hPoly : D U * V - U * D V = Polynomial.C c * (U * V) := by
    apply (RatFunc.algebraMap_injective L)
    change Δ f = e (Polynomial.C c) * f at h
    rw [← hFrac, Derivation.leibniz_div] at h
    have hDU : Δ (e U) = e (D U) := formalLaurentLogDerivation_to_field q hq.ne' U
    have hDV : Δ (e V) = e (D V) := formalLaurentLogDerivation_to_field q hq.ne' V
    rw [hDU, hDV] at h
    simp only [smul_eq_mul] at h
    apply mul_right_cancel₀ hV'
    simp only [map_sub, map_mul]
    field_simp [hV'] at h
    change (e (D U) * e V - e U * e (D V)) * e V = RatFunc.C c * (e U * e V) * e V
    linear_combination h
  have hTop := congrArg (fun p : P => p.coeff (U.natDegree + V.natDegree)) hPoly
  dsimp only at hTop
  rw [Polynomial.coeff_sub, polynomial_coeff_mul_at_upper_bounds _ _ _ _ (formalLaurentLogDerivation_natDegree_le q U) le_rfl,
    polynomial_coeff_mul_at_upper_bounds _ _ _ _ le_rfl (formalLaurentLogDerivation_natDegree_le q V),
    coeff_C_mul, polynomial_coeff_mul_at_upper_bounds _ _ _ _ le_rfl le_rfl,
    formalLaurentLogDerivation_coeff_natDegree, formalLaurentLogDerivation_coeff_natDegree,
    coeff_natDegree, coeff_natDegree] at hTop
  have hUlead : U.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hU
  have hVlead : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hV
  let u := U.leadingCoeff / V.leadingCoeff
  have hu : u ≠ 0 := div_ne_zero hUlead hVlead
  have hEigen : ρ * laurentEuler u = c * u := by
    change ρ * laurentEulerDerivation u = _
    rw [show u = U.leadingCoeff / V.leadingCoeff from rfl, Derivation.leibniz_div]
    simp only [laurentEulerDerivation_apply, smul_eq_mul]
    change ρ * laurentEuler U.leadingCoeff * V.leadingCoeff - U.leadingCoeff * (ρ * laurentEuler V.leadingCoeff) =
      c * (U.leadingCoeff * V.leadingCoeff) at hTop
    field_simp [hVlead]
    linear_combination V.leadingCoeff * hTop
  exact laurentEuler_ne_pole_eigen q hq u hu slope hSlope hEigen

/-- The actual infinity derivation extends to the Laurent-log fraction field. -/
def formalInfinityAmbientDerivation (q : ℕ) (hq : 0 < q) : Derivation K E E := by
  let a := -e (Polynomial.C (single (q : ℤ) (1 : K)))
  let d := formalAmbientDerivation (k := K) q hq.ne'
  refine Derivation.mk' ((LinearMap.mulLeft K a).comp d.toLinearMap) ?_
  intro u v
  change a * d (u * v) = u * (a * d v) + v * (a * d u)
  rw [d.leibniz]
  simp only [smul_eq_mul]
  ring

theorem formalInfinityAmbientDerivation_to_field (q : ℕ) (hq : 0 < q) (p : P) :
    formalInfinityAmbientDerivation q hq (e p) = e (formalInfinityLaurentLogDerivation q p) := by
  change -e (Polynomial.C (single (q : ℤ) (1 : K))) * formalAmbientDerivation q hq.ne' (e p) =
    e (-Polynomial.C (single (q : ℤ) (1 : K)) * formalLaurentLogDerivation q p)
  rw [formalLaurentLogDerivation_to_field, map_mul, map_neg]

/-- A nonzero vector of the coefficient fraction field has constant
logarithmic derivative only with slope zero, and then it is a scalar. -/
theorem formalInfinityAmbientDerivation_eigen (q : ℕ) (hq : 0 < q) (slope : K) (f : E)
    (h : formalInfinityAmbientDerivation q hq f = algebraMap K E slope * f) (hf : f ≠ 0) :
    slope = 0 ∧ ∃ c : K, algebraMap K E c = f := by
  let w := Polynomial.C (single (q : ℤ) (1 : K))
  let v := Polynomial.C (single (-(q : ℤ)) (-slope))
  have hw : -e w ≠ 0 := neg_ne_zero.mpr (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr (single_ne_zero one_ne_zero)))
  have hMon : -e w * e v = algebraMap K E slope := by
    have hSingle : -(single (0 : ℤ) (-slope) : L) = single 0 slope := by
      apply HahnSeries.ext
      funext i
      simp only [HahnSeries.coeff_neg, coeff_single]
      split_ifs <;> simp
    calc
      -e w * e v = -e (Polynomial.C (single (q : ℤ) (1 : K) * single (-(q : ℤ)) (-slope))) := by
        rw [Polynomial.C_mul, map_mul, neg_mul]
      _ = e (Polynomial.C (single 0 slope)) := by
        rw [single_mul_single, add_neg_cancel, one_mul, ← map_neg, ← Polynomial.C_neg, hSingle]
      _ = _ := by
        change seriesRationalScalar slope = algebraMap K E slope
        exact seriesRationalScalar_eq_algebraMap slope
  have hAux : formalAmbientDerivation q hq.ne' f = e v * f := by
    apply mul_left_cancel₀ hw
    rw [← mul_assoc, hMon]
    exact h
  have hSlope : slope = 0 := by
    by_cases hz : slope = 0
    · exact hz
    · exact (formalAmbientDerivation_ne_negativeMonomial_eigen q hq f hf (-slope) (neg_ne_zero.mpr hz) hAux).elim
  have hZero : formalAmbientDerivation q hq.ne' f = 0 := by
    change -e w * formalAmbientDerivation q hq.ne' f = algebraMap K E slope * f at h
    rw [hSlope, map_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hw
  exact ⟨hSlope, (formalAmbientDerivation_constants q hq.ne' f).mp hZero⟩

end EValuesFactorization
