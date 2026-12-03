import EValuesFactorization.InverseFourierPhaseEulerNormalForm
import FrobeniusIntegerShiftIndependence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Frobenius amplitudes for a finite center of the literal inverse Fourier operator. -/

noncomputable section

open Polynomial StrictEUnit
open scoped LaurentSeries BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

local notation "B" => Polynomial (LaurentSeries K)

/-- The amplitude attached to a root and a logarithmic order of the actual phase symbol. -/
def inverseFourierPhaseFrobeniusAmplitude (r m d : ℕ) (p : Fin (r + 1) → K[X])
    (i : frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r m d p 0)) : B :=
  let S := inverseFourierPhaseEulerSymbols r m d p
  polynomialLogFrobeniusAmplitude S (frobeniusRootSeedExponent (S 0) i)
    (frobeniusRootSeedPolynomial (S 0) i)

theorem inverseFourierPhaseFrobeniusAmplitude_ne_zero (r m d : ℕ) (p : Fin (r + 1) → K[X])
    (i : frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r m d p 0)) :
    inverseFourierPhaseFrobeniusAmplitude r m d p i ≠ 0 := by
  unfold inverseFourierPhaseFrobeniusAmplitude
  apply polynomialLogFrobeniusAmplitude_ne_zero
  exact pow_ne_zero _ X_ne_zero

section Equation

attribute [local instance 2500] inverseFourierPhaseSelfModule inverseFourierPhaseGroundModule

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Every chosen root seed solves the exact local phase operator. -/
theorem inverseFourierPhaseFrobeniusAmplitude_equation (r d : ℕ) (p : Fin (r + 1) → K[X])
    (hDegree : ∀ j, (p j).natDegree ≤ d) (hReg : ReciprocalRegularSingularBounds r p) :
    let m := (p (Fin.last r)).natTrailingDegree
    let S := inverseFourierPhaseEulerSymbols r m d p
    ∀ i : frobeniusRootSeedIndex (S 0),
      inverseFourierPhaseLogAction r p (frobeniusRootSeedExponent (S 0) i)
        (inverseFourierPhaseFrobeniusAmplitude r m d p i) = 0 := by
  let m := (p (Fin.last r)).natTrailingDegree
  let S := inverseFourierPhaseEulerSymbols r m d p
  change ∀ i : frobeniusRootSeedIndex (S 0),
    inverseFourierPhaseLogAction r p (frobeniusRootSeedExponent (S 0) i)
      (inverseFourierPhaseFrobeniusAmplitude r m d p i) = 0
  intro i
  let b (j : Fin (d + 1)) : PowerSeries K := inverseFourierPhaseEulerCoefficient r m p j.val
  let ρ := frobeniusRootSeedExponent (S 0) i
  let u := frobeniusRootSeedPolynomial (S 0) i
  have hCoeff : (fun j k => PowerSeries.coeff K k (b j)) =
      fun (j : Fin (d + 1)) k => (inverseFourierPhaseEulerCoefficient r m p j.val).coeff k := by
    ext j k
    simp [b]
  have hEquation := polynomialLogFrobeniusAmplitude_ring_equation d b ρ u
  rw [hCoeff] at hEquation
  change (S 0 ≠ 0 → shiftedPolynomialDifferentialOperator ρ (S 0) u = 0 → _) at hEquation
  specialize hEquation (frobeniusRootSeedIndex_ne_zero _ i) (frobeniusRootSeedPolynomial_mem_kernel _ i)
  have hSum : (∑ j : Fin (d + 1), Polynomial.C (b j : LaurentSeries K) *
      (fun f : B => logPolynomialEuler (1 : K) f + ρ • f)^[j.val]
        (polynomialLogFrobeniusAmplitude S ρ u)) = 0 := hEquation
  rw [inverseFourierPhaseLogAction_eq_euler r d p hDegree hReg]
  change _ * (∑ j : Fin (d + 1), Polynomial.C (b j : LaurentSeries K) *
    (fun f : B => logPolynomialEuler (1 : K) f + ρ • f)^[j.val]
      (polynomialLogFrobeniusAmplitude S ρ u)) = 0
  rw [hSum]
  exact mul_zero _

end Equation

omit [CharZero K] in
/-- A Fuchs center of multiplicity `m` contributes `m` exact phase seeds,
with multiplicity, when the coefficient field is algebraically closed. -/
theorem card_inverseFourierPhaseFrobeniusSeeds [IsAlgClosed K] (r d : ℕ)
    (p : Fin (r + 1) → K[X]) (hDegree : ∀ j, (p j).natDegree ≤ d)
    (hReg : ReciprocalRegularSingularBounds r p) (hLeading : p (Fin.last r) ≠ 0) :
    let m := (p (Fin.last r)).natTrailingDegree
    Fintype.card (frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r m d p 0)) = m := by
  let m := (p (Fin.last r)).natTrailingDegree
  let c (j : Fin (r + 1)) := (p j).coeff (m + j.val - r)
  change Fintype.card (frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r m d p 0)) = m
  rw [inverseFourierPhaseEulerSymbols_zero r d p hDegree hReg]
  apply frobeniusRootSeedIndex_card_order _ (IsAlgClosed.splits _) _
  change ((inverseFourierPhaseIndicial r m c).comp (-X)).natDegree = m
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  apply inverseFourierPhaseIndicial_natDegree
  rw [show c (Fin.last r) = (p (Fin.last r)).coeff m by simp [c]]
  exact coeff_natTrailingDegree_ne_zero.mpr hLeading

omit [CharZero K] in
/-- Rational roots of the inverse Fourier face give rational reciprocal exponents. -/
theorem inverseFourierPhaseFrobeniusSeed_rational (r d : ℕ) (p : Fin (r + 1) → K[X])
    (hDegree : ∀ j, (p j).natDegree ≤ d) (hReg : ReciprocalRegularSingularBounds r p) :
    let m := (p (Fin.last r)).natTrailingDegree
    let J := inverseFourierPhaseIndicial r m (fun j => (p j).coeff (m + j.val - r))
    let S := inverseFourierPhaseEulerSymbols r m d p
    (∀ x, J.eval x = 0 → ∃ q : ℚ, (q : K) = x) →
    ∀ i : frobeniusRootSeedIndex (S 0), ∃ q : ℚ, (q : K) = frobeniusRootSeedExponent (S 0) i := by
  let m := (p (Fin.last r)).natTrailingDegree
  let S := inverseFourierPhaseEulerSymbols r m d p
  let J := inverseFourierPhaseIndicial r m (fun j => (p j).coeff (m + j.val - r))
  change (∀ x, J.eval x = 0 → ∃ q : ℚ, (q : K) = x) →
    ∀ i : frobeniusRootSeedIndex (S 0), ∃ q : ℚ, (q : K) = frobeniusRootSeedExponent (S 0) i
  intro hRat i
  let ρ := frobeniusRootSeedExponent (S 0) i
  have hRoot : (S 0).eval ρ = 0 :=
    frobeniusRootSeedExponent_isRoot _ i
  have hS : S 0 = J.comp (-X) := inverseFourierPhaseEulerSymbols_zero r d p hDegree hReg
  rw [hS, eval_comp, eval_neg, eval_X] at hRoot
  obtain ⟨q, hq⟩ := hRat (-ρ) hRoot
  refine ⟨-q, ?_⟩
  change ((-q : ℚ) : K) = ρ
  rw [Rat.cast_neg, hq, neg_neg]

set_option maxHeartbeats 1300000 in
/-- Integer shifts to a common base exponent preserve independence of the
exact amplitudes in that resonance class. -/
theorem inverseFourierPhaseFrobeniusAmplitude_resonance_linearIndependent
    (r m d : ℕ) (p : Fin (r + 1) → K[X]) {ι : Type*} [Fintype ι]
    (i : ι → frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r m d p 0))
    (hi : Function.Injective i) (ξ : K) (s : ι → ℤ)
    (hs : ∀ k, frobeniusRootSeedExponent _ (i k) = ξ + (s k : K)) :
    LinearIndependent K (fun k => frobeniusIntegerShift (s k)
       (inverseFourierPhaseFrobeniusAmplitude r m d p (i k))) := by
  let S := inverseFourierPhaseEulerSymbols r m d p
  have hPairs : Function.Injective (fun k => (s k, frobeniusRootSeedOrder (S 0) (i k))) := by
    intro k l hkl
    apply hi
    apply frobeniusRootSeedIndex_ext _ _ (congrArg Prod.snd hkl)
    have hShift : s k = s l := congrArg Prod.fst hkl
    rw [hs k, hs l, hShift]
  exact polynomialLogFrobeniusAmplitude_integerShift_linearIndependent S
    (fun k => frobeniusRootSeedExponent (S 0) (i k)) s (fun k => frobeniusRootSeedOrder (S 0) (i k)) hPairs

end EValuesFactorization
