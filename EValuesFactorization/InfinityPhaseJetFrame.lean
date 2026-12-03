import EValuesFactorization.InfinityLaurentEvaluation
import Stage28LaurentCompanion

/-! The derivative jets of the actual homogeneous scalar solutions. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix BigOperators

namespace EValuesFactorization

variable {K α : Type*} [Field K] [CharZero K]

local notation "L" => LaurentSeries K
local notation "B" => Polynomial L
local notation "P" => LaurentLattice α B
local notation "LP" => LaurentPolynomial K

local instance (priority := 2500) infinityJetGroundModule : Module K B := Algebra.toModule
attribute [local instance 2500] AddMonoidAlgebra.module Finsupp.module Matrix.smul Matrix.module

private def finiteLaurentOrdinaryCoefficient (l : ℕ) (c : K) (f : K[X]) : LP :=
  -(LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-(l : ℤ)) * Polynomial.toLaurent f)

/-- The literal ordinary companion with Laurent entries and monomial leading coefficient. -/
def finiteLaurentOrdinaryCompanion (n l : ℕ) (c : K) (f : Fin (n + 1) → K[X]) :
    Matrix (Fin n) (Fin n) LP := fun i j =>
  if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0)
  else finiteLaurentOrdinaryCoefficient l c (f j.castSucc)

set_option maxHeartbeats 1300000 in
/-- The ordinary and Euler companions used at the two points differ by the exact coordinate. -/
theorem finiteLaurentOrdinaryCompanion_eq (k : Subfield ℂ) (n l : ℕ) (c : k)
    (f : Fin (n + 1) → Polynomial k) :
    finiteLaurentOrdinaryCompanion n l c f =
      (LaurentPolynomial.T (-1) : LaurentPolynomial k) • stage28_laurentCompanion k n l c f := by
  apply Matrix.ext
  intro i j
  simp only [finiteLaurentOrdinaryCompanion, finiteLaurentOrdinaryCoefficient, stage28_laurentCompanion,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by norm_num, LaurentPolynomial.T_zero]
  · rw [mul_zero]
  · rw [mul_neg]
    congr 1
    calc
      _ = LaurentPolynomial.C c⁻¹ * (LaurentPolynomial.T (-1) * LaurentPolynomial.T (1 - (l : ℤ))) *
          Polynomial.toLaurent (f j.castSucc) := by
        rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + (1 - (l : ℤ)) = -(l : ℤ) by omega]
      _ = _ := by ring

omit [CharZero K] in
private theorem phaseDerivation_iterate_single (q : ℕ) (wt : (α →₀ ℤ) →+ K)
    (a : α →₀ ℤ) (f : B) (i : ℕ) :
    (phaseDerivation (formalInfinityLaurentLogDerivation q) wt)^[i]
      (AddMonoidAlgebra.single a f) =
        AddMonoidAlgebra.single a
          ((fun g => formalInfinityLaurentLogDerivation q g + wt a • g)^[i] f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, phaseDerivation_single]

omit [CharZero K] in
private theorem phaseLaurentEval_toLaurent (q : ℕ) (hq : 0 < q) (f : K[X]) :
    (AddMonoidAlgebra.single 0
      (Polynomial.C (infinityLaurentEvaluation q hq (Polynomial.toLaurent f))) : P) =
      Polynomial.aeval (AddMonoidAlgebra.single 0 (Polynomial.C (single (-(q : ℤ)) (1 : K))) : P) f := by
  let e : B →ₐ[K] P := AddMonoidAlgebra.singleZeroAlgHom
  let c : L →ₐ[K] B := IsScalarTower.toAlgHom K L B
  rw [infinityLaurentEvaluation_toLaurent q hq]
  change (e.comp c) (Polynomial.aeval (single (-(q : ℤ)) (1 : K) : L) f) = _
  rw [← AlgHom.comp_apply, ← aeval_algHom]
  rfl

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
private theorem infinityPhaseJet_recurrence (q : ℕ) (hq : 0 < q)
    (wt : (α →₀ ℤ) →+ K) (a : α →₀ ℤ) (n l : ℕ) (c : K)
    (f : Fin (n + 1) → K[X]) (hc : c ≠ 0) (hLead : f (Fin.last n) = Polynomial.monomial l c)
    (v : B) (hScalar : formalInfinityScalarAction q wt n f (AddMonoidAlgebra.single a v) = 0) :
    let b := fun g : B => formalInfinityLaurentLogDerivation q g + wt a • g
    ∑ j : Fin n,
      Polynomial.C (infinityLaurentEvaluation q hq
        (finiteLaurentOrdinaryCoefficient l c (f j.castSucc))) * b^[j.val] v = b^[n] v := by
  let b := fun g : B => formalInfinityLaurentLogDerivation q g + wt a • g
  let e := infinityLaurentEvaluation (K := K) q hq
  let σ : B →+ P := AddMonoidAlgebra.singleAddHom a
  let h (j : Fin (n + 1)) := e (Polynomial.toLaurent (f j))
  simp only [formalInfinityScalarAction, ← phaseLaurentEval_toLaurent q hq,
    phaseDerivation_iterate_single, AddMonoidAlgebra.single_mul_single, zero_add] at hScalar
  change (∑ j : Fin (n + 1), σ (Polynomial.C (h j) * b^[j.val] v)) = 0 at hScalar
  rw [← map_sum σ, ← map_zero σ] at hScalar
  have hSum := Finsupp.single_injective a hScalar
  rw [Fin.sum_univ_castSucc, Fin.val_last] at hSum
  let u := e (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-(l : ℤ)))
  have hCancel : u * h (Fin.last n) = 1 := by
    change e (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-(l : ℤ))) *
      e (Polynomial.toLaurent (f (Fin.last n))) = 1
    rw [← map_mul e, hLead, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul (Polynomial.toLaurent : K[X] →+* LP), map_pow (Polynomial.toLaurent : K[X] →+* LP),
      Polynomial.toLaurent_C, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
    have hProd : (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-(l : ℤ))) *
        (LaurentPolynomial.C c * LaurentPolynomial.T (l : ℤ)) = 1 := by
      calc
        _ = (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.C c) *
            (LaurentPolynomial.T (-(l : ℤ)) * LaurentPolynomial.T (l : ℤ)) := by ring
        _ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one, ← LaurentPolynomial.T_add, neg_add_cancel,
            LaurentPolynomial.T_zero, one_mul]
    rw [hProd, map_one]
  have hTop := congrArg (fun z : B => Polynomial.C u * z) hSum
  change Polynomial.C u * ((∑ j : Fin n, Polynomial.C (h j.castSucc) * b^[j.val] v) +
    Polynomial.C (h (Fin.last n)) * b^[n] v) = Polynomial.C u * 0 at hTop
  rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hCancel, Polynomial.C_1, one_mul, mul_zero] at hTop
  have hCoeff (j : Fin n) : e (finiteLaurentOrdinaryCoefficient l c (f j.castSucc)) =
      -(u * h j.castSucc) := by
    rw [finiteLaurentOrdinaryCoefficient, map_neg, map_mul]
  change (∑ j : Fin n, Polynomial.C (e (finiteLaurentOrdinaryCoefficient l c (f j.castSucc))) *
    b^[j.val] v) = b^[n] v
  calc
    _ = -(Polynomial.C u * ∑ j : Fin n, Polynomial.C (h j.castSucc) * b^[j.val] v) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hCoeff, Polynomial.C_neg, Polynomial.C_mul]
      ring
    _ = _ := (eq_neg_of_add_eq_zero_right hTop).symm

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The ordinary derivatives of the homogeneous scalar solutions give the
coefficient matrix for the exact Laurent companion at the infinity chart. -/
theorem infinityPhaseJet_coefficientEquation (q : ℕ) (hq : 0 < q)
    (wt : (α →₀ ℤ) →+ K) (phase : Fin n → (α →₀ ℤ)) (l : ℕ) (c : K)
    (f : Fin (n + 1) → K[X]) (hc : c ≠ 0) (hLead : f (Fin.last n) = Polynomial.monomial l c)
    (v : Fin n → B) (hScalar : ∀ j, formalInfinityScalarAction q wt n f
      (AddMonoidAlgebra.single (phase j) (v j)) = 0) :
    let A := (finiteLaurentOrdinaryCompanion n l c f).map (infinityLaurentEvaluation q hq)
    let V : Matrix (Fin n) (Fin n) B := fun i j =>
      (fun g => formalInfinityLaurentLogDerivation q g + wt (phase j) • g)^[i.val] (v j)
    matrixDerivative (formalInfinityLaurentLogDerivation q) V =
      A.map Polynomial.C * V - V * Matrix.diagonal (fun j => algebraMap K B (wt (phase j))) := by
  classical
  let A := (finiteLaurentOrdinaryCompanion n l c f).map (infinityLaurentEvaluation q hq)
  let b (j : Fin n) := fun g : B => formalInfinityLaurentLogDerivation q g + wt (phase j) • g
  let V : Matrix (Fin n) (Fin n) B := fun i j => (b j)^[i.val] (v j)
  apply Matrix.ext
  intro i j
  change formalInfinityLaurentLogDerivation q (V i j) =
    (A.map Polynomial.C * V - V * Matrix.diagonal (fun j => algebraMap K B (wt (phase j)))) i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  apply eq_sub_of_add_eq
  have hAction : formalInfinityLaurentLogDerivation q (V i j) + V i j * algebraMap K B (wt (phase j)) =
      (b j)^[i.val + 1] (v j) := by
    rw [Function.iterate_succ_apply']
    change _ = formalInfinityLaurentLogDerivation q (V i j) + wt (phase j) • V i j
    rw [Algebra.smul_def, mul_comm (algebraMap K B _)]
  rw [hAction]
  simp only [A, Matrix.mul_apply, Matrix.map_apply, finiteLaurentOrdinaryCompanion]
  by_cases hi : i.val + 1 < n
  · let k : Fin n := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single k]
    · simp [hi, V, k]
    · intro a _ ha
      simp [hi, show a.val ≠ i.val + 1 from fun he => ha (Fin.ext he)]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · have hLast : i.val + 1 = n := by omega
    simp only [if_neg hi, hLast, if_neg (Nat.lt_irrefl n), V]
    exact Eq.symm (infinityPhaseJet_recurrence q hq wt (phase j) n l c f hc hLead (v j) (hScalar j))

end EValuesFactorization
