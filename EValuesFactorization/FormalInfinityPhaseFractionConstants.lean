import EValuesFactorization.FormalInfinityFractionSpectrum
import EValuesFactorization.PhaseFractionConstants

/-! The fraction field of the formal exponential phase algebra has the
original constants. -/

noncomputable section

open StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {k α : Type*} [Field k] [CharZero k] [LinearOrder α]

local notation "B" => (LaurentSeries k)[X]
local notation "E" => RatFunc (LaurentSeries k)
local notation "P" => LaurentLattice α B

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The detected constant logarithmic derivative of a quotient of two
Laurent-log polynomials forces slope zero and a constant ratio. -/
theorem formalInfinityLaurentLog_horizontalRatio
    (q : ℕ) (hq : 0 < q) (c : k) (x y : B) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : formalInfinityLaurentLogDerivation q x * y - x * formalInfinityLaurentLogDerivation q y =
      algebraMap k B c * (x * y)) :
    c = 0 ∧ ∃ z : k, x = algebraMap k B z * y := by
  let e : B →ₐ[k] E := stage38_logAmbient
  let d := formalInfinityAmbientDerivation (K := k) q hq
  have hxe : e x ≠ 0 := RatFunc.algebraMap_ne_zero hx
  have hye : e y ≠ 0 := RatFunc.algebraMap_ne_zero hy
  have hcross : d (e x) * e y - e x * d (e y) = algebraMap k E c * (e x * e y) := by
    have h' := congrArg e h
    change e (formalInfinityLaurentLogDerivation q x * y - x * formalInfinityLaurentLogDerivation q y) =
      e (algebraMap k B c * (x * y)) at h'
    have hX : d (e x) = e (formalInfinityLaurentLogDerivation q x) :=
      formalInfinityAmbientDerivation_to_field q hq x
    have hY : d (e y) = e (formalInfinityLaurentLogDerivation q y) :=
      formalInfinityAmbientDerivation_to_field q hq y
    simp only [map_sub e, map_mul e, e.commutes, ← hX, ← hY] at h'
    exact h'
  have hDer : d (e x / e y) = algebraMap k E c * (e x / e y) := by
    rw [d.leibniz_div]
    simp only [smul_eq_mul]
    rw [mul_comm (e y) (d (e x)), hcross]
    field_simp
    ring
  obtain ⟨hc, z, hz⟩ := formalInfinityAmbientDerivation_eigen q hq c (e x / e y) hDer (div_ne_zero hxe hye)
  refine ⟨hc, z, stage38_logAmbient_injective ?_⟩
  have hz' := (eq_div_iff hye).mp hz
  change e x = e (algebraMap k B z * y)
  rw [map_mul e, e.commutes, hz']

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- In the actual formal Laurent-log phase field, a horizontal rational
expression in the exponential symbols lies in the original coefficient field. -/
theorem exists_scalar_of_formalInfinityPhaseFractionDerivation_eq_zero [IsDomain P]
    {F : Type*} [Field F] [Algebra P F] [IsFractionRing P F]
    [Algebra k F] [IsScalarTower k P F]
    (q : ℕ) (hq : 0 < q) (w : (α →₀ ℤ) →+ k) (hw : Function.Injective w)
    (f : F)
    (hf : derivationFractionField (phaseDerivation (formalInfinityLaurentLogDerivation q) w) f = 0) :
    ∃ c : k, f = algebraMap k F c :=
  exists_scalar_of_phaseFractionDerivation_eq_zero
    (formalInfinityLaurentLogDerivation q) w hw (formalInfinityLaurentLog_horizontalRatio q hq) f hf

end EValuesFactorization
