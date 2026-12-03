import EValuesFactorization.BorelFourierPhaseIndicial
import LogPolynomialConstants
import Mathlib.Algebra.Algebra.Tower

/-! In the reciprocal Laurent-log ring the phase-shifted Weyl monomial
acts by its falling polynomial in the actual Euler derivation. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "B" => Polynomial (LaurentSeries K)

local instance (priority := 2500) inverseFourierPhaseSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) inverseFourierPhaseGroundModule : Module K B := Algebra.toModule

/-- The Euler operator on amplitudes after removing the external power `w^ρ`. -/
def inverseFourierPhaseEuler (ρ : K) : Module.End K B where
  toFun p := logPolynomialEuler 1 p + ρ • p
  map_add' p q := by
    rw [logPolynomialEuler_add]
    simp only [Algebra.smul_def]
    ring
  map_smul' c p := by
    simp only [RingHom.id_apply, Algebra.smul_def, logPolynomialEuler_mul,
      logPolynomialEuler_algebraMap, zero_mul, zero_add]
    ring

local notation "wPower" n:max => Polynomial.C (HahnSeries.single (n : ℤ) (1 : K))

/-- The target ordinary derivative under `w=1/z`, acting on the logarithmic
amplitude with external exponent `ρ` in `w`. -/
def inverseFourierPhaseLogDerivative (ρ : K) (p : B) : B :=
  -(wPower 1 * inverseFourierPhaseEuler ρ p)

private theorem inverseFourierPhaseEuler_wPower (ρ : K) (a : ℤ) (p : B) :
    inverseFourierPhaseEuler ρ (wPower a * p) = wPower a * (inverseFourierPhaseEuler ρ p + (a : K) • p) := by
  have hSingle : laurentEuler (HahnSeries.single a (1 : K)) = HahnSeries.single a (a : K) := by
    ext n
    rw [laurentEuler_coeff, coeff_single, coeff_single]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  have hMono : (a : K) • (wPower a : B) = Polynomial.C (HahnSeries.single a (a : K)) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, ← Polynomial.C_mul, HahnSeries.single_mul_single, zero_add, mul_one]
  change logPolynomialEuler 1 (wPower a * p) + ρ • (wPower a * p) =
    wPower a * (logPolynomialEuler 1 p + ρ • p + (a : K) • p)
  rw [logPolynomialEuler_mul, logPolynomialEuler_C, hSingle, ← hMono]
  simp only [Algebra.smul_def]
  ring

theorem inverseFourierPhaseLogDerivative_wPower (ρ : K) (a : ℤ) (p : B) :
    inverseFourierPhaseLogDerivative ρ (wPower a * p) =
      wPower (a + 1) * ((-(a : K)) • p - inverseFourierPhaseEuler ρ p) := by
  rw [inverseFourierPhaseLogDerivative, inverseFourierPhaseEuler_wPower, ← mul_assoc, ← Polynomial.C_mul,
    HahnSeries.single_mul_single, one_mul, add_comm 1 a]
  simp only [Algebra.smul_def, map_neg]
  ring

/-- Falling powers of an endomorphism, with all scalar factors in their
actual action on the Laurent-log amplitudes. -/
def phaseFallingEnd (E : Module.End K B) : ℕ → Module.End K B
  | 0 => 1
  | l + 1 => (E - (l : Module.End K B)) * phaseFallingEnd E l

private def phaseScalarEnd (a : K) : Module.End K B where
  toFun p := algebraMap K B a * p
  map_add' p q := mul_add _ _ _
  map_smul' c p := by simp only [RingHom.id_apply, Algebra.smul_def]; ring

private theorem phaseScalarEnd_apply (a : K) (p : B) : phaseScalarEnd a p = a • p :=
  (Algebra.smul_def a p).symm

def phaseScalarEndHom : K →+* Module.End K B where
  toFun := phaseScalarEnd
  map_zero' := LinearMap.ext fun p => by simp only [phaseScalarEnd_apply, zero_smul, LinearMap.zero_apply]
  map_one' := LinearMap.ext fun p => by
    change algebraMap K B (1 : K) * p = p
    rw [map_one, one_mul]
  map_add' a b := LinearMap.ext fun p => by
    simp only [phaseScalarEnd_apply, LinearMap.add_apply, add_smul]
  map_mul' a b := LinearMap.ext fun p => by
    change algebraMap K B (a * b) * p = algebraMap K B a * (algebraMap K B b * p)
    rw [map_mul, mul_assoc]

@[simp] theorem phaseScalarEndHom_apply (c : K) (f : B) :
    phaseScalarEndHom c f = c • f := phaseScalarEnd_apply c f

/-- Evaluate an Euler polynomial on a fixed external phase exponent. -/
def inverseFourierPhaseEulerEval (ρ : K) : K[X] →+* Module.End K B :=
  Polynomial.eval₂RingHom' phaseScalarEndHom (inverseFourierPhaseEuler ρ) (by
    intro a
    apply LinearMap.ext
    intro p
    change phaseScalarEnd a (inverseFourierPhaseEuler ρ p) = inverseFourierPhaseEuler ρ (phaseScalarEnd a p)
    rw [phaseScalarEnd_apply, phaseScalarEnd_apply, map_smul])

@[simp] theorem inverseFourierPhaseEulerEval_C (ρ c : K) :
    inverseFourierPhaseEulerEval ρ (Polynomial.C c) = phaseScalarEnd c := by
  change (Polynomial.C c).eval₂ phaseScalarEndHom (inverseFourierPhaseEuler ρ) = phaseScalarEnd c
  rw [eval₂_C]
  rfl

@[simp] theorem inverseFourierPhaseEulerEval_C_apply (ρ c : K) (p : B) :
    (inverseFourierPhaseEulerEval ρ (Polynomial.C c)) p = c • p := by
  rw [inverseFourierPhaseEulerEval_C, phaseScalarEnd_apply]

@[simp] theorem inverseFourierPhaseEulerEval_X (ρ : K) :
    inverseFourierPhaseEulerEval ρ X = inverseFourierPhaseEuler ρ := by
  change Polynomial.X.eval₂ phaseScalarEndHom (inverseFourierPhaseEuler ρ) = _
  rw [eval₂_X]

/-- The evaluation is the finite sum of actual iterates used in the
polynomial-log Frobenius recurrence. -/
theorem inverseFourierPhaseEulerEval_apply_sum (ρ : K) (P : K[X]) (d : ℕ) (hDegree : P.natDegree ≤ d) (p : B) :
    (inverseFourierPhaseEulerEval ρ P) p =
      ∑ i : Fin (d + 1), P.coeff i.val • (inverseFourierPhaseEuler ρ)^[i.val] p := by
  change (P.eval₂ phaseScalarEndHom (inverseFourierPhaseEuler ρ)) p = _
  rw [eval₂_eq_sum_range' phaseScalarEndHom (Nat.lt_succ_of_le hDegree), ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, Module.End.pow_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact phaseScalarEnd_apply _ _

/-- The literal falling endomorphism is the polynomial in the actual
Euler operator obtained by the signed change of indicial argument. -/
theorem phaseFallingEnd_eq_inverseFourierPhaseEulerEval (ρ a : K) (l : ℕ) :
    phaseFallingEnd (phaseScalarEnd a - inverseFourierPhaseEuler ρ) l =
      inverseFourierPhaseEulerEval ρ ((descPochhammer K l).comp (Polynomial.C a - X)) := by
  induction l with
  | zero => simp [phaseFallingEnd]
  | succ l ih =>
    rw [phaseFallingEnd, ih, descPochhammer_succ_right, mul_comm (descPochhammer K l), mul_comp, map_mul,
      sub_comp, X_comp, natCast_comp, map_sub, map_sub, map_natCast,
      inverseFourierPhaseEulerEval_C, inverseFourierPhaseEulerEval_X]

theorem phaseFallingEnd_eq_eval₂ (E : Module.End K B) (l : ℕ) :
    phaseFallingEnd E l = (descPochhammer ℤ l).eval₂ (Int.castRingHom (Module.End K B)) E := by
  induction l with
  | zero => simp [phaseFallingEnd]
  | succ l ih =>
    rw [phaseFallingEnd, descPochhammer_succ_right, mul_comm (descPochhammer ℤ l), eval₂_mul_noncomm]
    · simp [eval₂_sub, ih]
    · intro j
      exact Int.cast_commute _ _

set_option maxHeartbeats 1300000 in
/-- The actual ordered Weyl monomial `∂^l z^j` becomes a Laurent monomial
times the falling polynomial of the shifted Euler endomorphism. It acts
on arbitrary finite-log amplitudes, including all resonant log modes. -/
theorem inverseFourierPhaseLogDerivative_iterate_wPower (ρ : K) (a : ℤ) (p : B) (l : ℕ) :
    (inverseFourierPhaseLogDerivative ρ)^[l] (wPower a * p) =
      wPower (a + (l : ℤ)) *
        phaseFallingEnd (phaseScalarEnd (-(a : K)) - inverseFourierPhaseEuler ρ) l p := by
  let E := phaseScalarEnd (-(a : K)) - inverseFourierPhaseEuler ρ
  induction l with
  | zero => simp [phaseFallingEnd]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, inverseFourierPhaseLogDerivative_wPower,
      show a + ((l + 1 : ℕ) : ℤ) = (a + (l : ℤ)) + 1 by omega, phaseFallingEnd, Module.End.mul_apply]
    congr 1
    let b := phaseFallingEnd E l p
    change (-(a + (l : ℤ) : ℤ) : K) • b - inverseFourierPhaseEuler ρ b =
      (E - (l : Module.End K B)) b
    rw [LinearMap.sub_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul K]
    dsimp only [E]
    rw [LinearMap.sub_apply, phaseScalarEnd_apply, Int.cast_add, Int.cast_natCast, neg_add, add_smul, neg_smul]
    simp only [Algebra.smul_def, map_neg]
    ring

end EValuesFactorization
