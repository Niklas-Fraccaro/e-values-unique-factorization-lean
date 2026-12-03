import EValuesFactorization.InverseFourierPhaseLogOperator
import EValuesFactorization.FormalPhaseDifferential

/-! Realization of a rational reciprocal phase exponent by the actual ramified Laurent variable. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K]

local notation "B" => Polynomial (LaurentSeries K)
local notation "wPower" n:max => Polynomial.C (HahnSeries.single (n : ℤ) (1 : K))

attribute [local instance 2500] inverseFourierPhaseSelfModule inverseFourierPhaseGroundModule

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

/-- Put the exact finite-log amplitude in the `q`-ramified Laurent ring
and multiply by the monomial realizing exponent `s/q`. -/
def phaseRamifiedAmplitude (q : ℕ) (hq : 0 < q) (s : ℤ) (f : B) : B :=
  wPower s * stage38_logRamification q hq.ne' f

omit [CharZero K] in
theorem phaseRamifiedAmplitude_add (q : ℕ) (hq : 0 < q) (s : ℤ) (f g : B) :
    phaseRamifiedAmplitude q hq s (f + g) =
      phaseRamifiedAmplitude q hq s f + phaseRamifiedAmplitude q hq s g := by
  rw [phaseRamifiedAmplitude, map_add, mul_add]
  rfl

omit [CharZero K] in
theorem phaseRamifiedAmplitude_smul (q : ℕ) (hq : 0 < q) (s : ℤ) (a : K) (f : B) :
    phaseRamifiedAmplitude q hq s (a • f) = a • phaseRamifiedAmplitude q hq s f := by
  simp only [phaseRamifiedAmplitude, Algebra.smul_def, map_mul, AlgHom.commutes]
  ring

omit [CharZero K] in
theorem phaseRamifiedAmplitude_wPower (q : ℕ) (hq : 0 < q) (s n : ℤ) (f : B) :
    phaseRamifiedAmplitude q hq s (wPower n * f) = wPower ((q : ℤ) * n) * phaseRamifiedAmplitude q hq s f := by
  let e := TateDisk.formalLaurentExpand K q hq
  have he : e (single n (1 : K)) = single ((q : ℤ) * n) 1 := HahnSeries.embDomain_single
  change wPower s * (wPower n * f).map e = wPower ((q : ℤ) * n) * (wPower s * f.map e)
  rw [Polynomial.map_mul, Polynomial.map_C, he]
  ring

omit [CharZero K] in
private theorem formalLaurentLogDerivation_reciprocalMonomial (q : ℕ) (s : ℤ) :
    formalLaurentLogDerivation q (wPower s : B) = algebraMap K B ((s : K) / (q : K)) * wPower s := by
  have hEuler : laurentEuler (single s (1 : K)) = single s (s : K) := by
    apply HahnSeries.ext
    funext j
    rw [laurentEuler_coeff, coeff_single, coeff_single]
    split_ifs with h
    · rw [← h, mul_one]
    · rw [mul_zero]
  change algebraMap K B ((q : K)⁻¹) * logPolynomialEuler (q : K) (wPower s) = _
  rw [logPolynomialEuler_C, hEuler, formalLaurentLog_algebraMap, formalLaurentLog_algebraMap,
    ← Polynomial.C_mul, ← Polynomial.C_mul, single_mul_single, single_mul_single, zero_add,
    mul_one, div_eq_mul_inv, mul_comm ((q : K)⁻¹)]

/-- Under the actual infinity derivation, ramification realizes the full
externally shifted reciprocal derivative on a finite-log amplitude. -/
theorem phaseRamifiedAmplitude_derivative (q : ℕ) (hq : 0 < q) (s : ℤ) (f : B) :
    formalInfinityLaurentLogDerivation q (phaseRamifiedAmplitude q hq s f) =
      phaseRamifiedAmplitude q hq s (inverseFourierPhaseLogDerivative ((s : K) / (q : K)) f) := by
  let β := stage38_logRamification (K := K) q hq.ne'
  have hDerivOne : formalLaurentLogDerivation 1 (k := K) f = logPolynomialEuler 1 f := by
    change algebraMap K B (((1 : ℕ) : K)⁻¹) * logPolynomialEuler (((1 : ℕ) : K)) f = _
    simp
  have hDeriv : formalLaurentLogDerivation q (β f) = β (logPolynomialEuler 1 f) := by
    simpa only [one_mul, hDerivOne] using formalLaurentLogDerivation_powerCover (k := K) 1 q hq f
  have hMon : β (wPower 1) = wPower (q : ℤ) := by
    let e := TateDisk.formalLaurentExpand K q hq
    change (wPower 1 : B).map e = _
    rw [Polynomial.map_C]
    change Polynomial.C (e (single 1 1)) = _
    have he : e (single (1 : ℤ) (1 : K)) = single ((q : ℤ) * 1) 1 := HahnSeries.embDomain_single
    rw [he, mul_one]
  let ρ := (s : K) / (q : K)
  change -wPower (q : ℤ) * formalLaurentLogDerivation q (wPower s * β f) =
    wPower s * β (-(wPower 1 * inverseFourierPhaseEuler ρ f))
  rw [Derivation.leibniz, hDeriv, formalLaurentLogDerivation_reciprocalMonomial, map_neg, map_mul, hMon]
  change -wPower (q : ℤ) * (wPower s * β (logPolynomialEuler 1 f) +
      β f * (algebraMap K B ρ * wPower s)) =
    wPower s * -(wPower (q : ℤ) * β (logPolynomialEuler 1 f + ρ • f))
  simp only [Algebra.smul_def, map_add, map_mul, AlgHom.commutes]
  ring

/-- In the actual phase algebra, the selected homogeneous Laurent-log
amplitude gains exactly the logarithmic derivative of its phase. -/
theorem phaseRamifiedAmplitude_single_derivative (q : ℕ) (hq : 0 < q) (s : ℤ)
    (wt : (ι →₀ ℤ) →+ K) (a : ι →₀ ℤ) (f : B) :
    phaseDerivation (formalInfinityLaurentLogDerivation q) wt
        (AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s f)) =
      AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s
        (inverseFourierPhaseLogDerivative ((s : K) / (q : K)) f + wt a • f)) := by
  rw [phaseDerivation_single, phaseRamifiedAmplitude_derivative, phaseRamifiedAmplitude_add,
    phaseRamifiedAmplitude_smul]

/-- All ordinary derivatives stay in the same actual phase summand. -/
theorem phaseRamifiedAmplitude_single_iterate (q : ℕ) (hq : 0 < q) (s : ℤ)
    (wt : (ι →₀ ℤ) →+ K) (a : ι →₀ ℤ) (f : B) (n : ℕ) :
    (phaseDerivation (formalInfinityLaurentLogDerivation q) wt)^[n]
        (AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s f)) =
      AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s
        ((fun g => inverseFourierPhaseLogDerivative ((s : K) / (q : K)) g + wt a • g)^[n] f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, phaseRamifiedAmplitude_single_derivative]

omit [CharZero K] in
/-- Ramification and the chosen monomial preserve nonvanishing of each phase amplitude. -/
theorem phaseRamifiedAmplitude_injective (q : ℕ) (hq : 0 < q) (s : ℤ) :
    Function.Injective (phaseRamifiedAmplitude (K := K) q hq s) := by
  intro f g h
  apply stage38_logRamification_injective q hq.ne'
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (single_ne_zero one_ne_zero)) h

end EValuesFactorization
