import EValuesFactorization.ReciprocalCompanionGauge
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-! The exact triangular jet gauge has an integral Laurent inverse. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "F" => RatFunc K
local notation "e" => (algebraMap K[X] F)
local notation "z" => (RatFunc.X : F)
local notation "baseMap" => (Polynomial.mapRingHom (algebraMap ℤ K))

local instance (priority := 2500) reciprocalGaugeInverseSelfModule : Module F F := Semiring.toModule
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

private theorem reciprocalGaugeCoefficient_intRange (i j : ℕ) :
    reciprocalGaugeCoefficient (K := K) i j ∈ (baseMap).range := by
  let R := (baseMap : ℤ[X] →+* K[X]).range
  have hX : (X : K[X]) ∈ R := ⟨X, map_X _⟩
  have hDeriv {P : K[X]} (hP : P ∈ R) : P.derivative ∈ R := by
    rcases hP with ⟨Q, hQ⟩
    refine ⟨Q.derivative, ?_⟩
    change Q.map (algebraMap ℤ K) = P at hQ
    change Q.derivative.map (algebraMap ℤ K) = P.derivative
    rw [← derivative_map, hQ]
  induction i generalizing j with
  | zero =>
    rw [reciprocalGaugeCoefficient]
    split_ifs
    · exact hX
    · exact R.zero_mem
  | succ i ih =>
    rw [reciprocalGaugeCoefficient]
    exact R.sub_mem (R.mul_mem (R.neg_mem (R.pow_mem hX 2)) (hDeriv (ih j)))
      (R.mul_mem (R.pow_mem hX 2) (by split_ifs; exact R.zero_mem; exact ih _))

private theorem reciprocalCompanionJetGauge_det (r : ℕ) :
    (reciprocalCompanionJetGauge r : Matrix (Fin r) (Fin r) K[X]).det =
      C ((-1 : K) ^ (∑ i : Fin r, i.val)) * X ^ (∑ i : Fin r, (2 * i.val + 1)) := by
  classical
  let Q : Matrix (Fin r) (Fin r) K[X] := reciprocalCompanionJetGauge r
  have hLower : Q.BlockTriangular OrderDual.toDual := by
    intro i j h
    exact reciprocalGaugeCoefficient_above i.val j.val h
  change Q.det = _
  rw [Matrix.det_of_lowerTriangular Q hLower]
  simp only [Q, reciprocalCompanionJetGauge, reciprocalGaugeCoefficient_diagonal, Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_pow_eq_pow_sum]

/-- The exact jet gauge and its inverse are defined over integer
polynomials after clearing a single Laurent monomial on the inverse. -/
theorem exists_reciprocalCompanionJetGauge_integerInverse (r : ℕ) :
    ∃ (M : ℕ) (Qnum Pnum : Matrix (Fin r) (Fin r) ℤ[X]),
      Qnum.map baseMap = reciprocalCompanionJetGauge r ∧
      let Q := (reciprocalCompanionJetGauge r : Matrix (Fin r) (Fin r) K[X]).map e
      let P := Pnum.map (fun p => e (baseMap p) / z ^ M)
      Q * P = 1 ∧ P * Q = 1 := by
  classical
  choose Qz hQz using fun i j : Fin r => reciprocalGaugeCoefficient_intRange (K := K) i.val j.val
  let Qz : Matrix (Fin r) (Fin r) ℤ[X] := Qz
  let Q := (reciprocalCompanionJetGauge r : Matrix (Fin r) (Fin r) K[X]).map e
  let N := ∑ i : Fin r, (2 * i.val + 1)
  let a := ∑ i : Fin r, i.val
  let Pz := ((-1 : ℤ[X]) ^ a) • Matrix.adjugate Qz
  let P := Pz.map (fun p => e (baseMap p) / z ^ N)
  let g := (e : K[X] →+* F).comp baseMap
  have hMap : Qz.map baseMap = reciprocalCompanionJetGauge r := Matrix.ext hQz
  have hQ : g.mapMatrix Qz = Q := by
    apply Matrix.ext
    intro i j
    exact congrArg e (hQz i j)
  have hDet : Q.det = (-1 : F) ^ a * z ^ N := by
    change ((e : K[X] →+* F).mapMatrix (reciprocalCompanionJetGauge r)).det = _
    have hC : e (C ((-1 : K) ^ a)) = (-1 : F) ^ a := by
      change e (algebraMap K K[X] ((-1 : K) ^ a)) = _
      rw [← IsScalarTower.algebraMap_apply, map_pow, map_neg, map_one]
    rw [← RingHom.map_det, reciprocalCompanionJetGauge_det, map_mul, hC, map_pow, RatFunc.algebraMap_X]
  have hAdj : g.mapMatrix (Matrix.adjugate Qz) = Matrix.adjugate Q := by rw [RingHom.map_adjugate, hQ]
  have hP : P = (z ^ N)⁻¹ • ((-1 : F) ^ a • Matrix.adjugate Q) := by
    apply Matrix.ext
    intro i j
    change g (((-1 : ℤ[X]) ^ a) * Matrix.adjugate Qz i j) / z ^ N = _
    rw [map_mul, map_pow, map_neg, map_one]
    have hEntry := congrArg (fun M : Matrix (Fin r) (Fin r) F => M i j) hAdj
    change g (Matrix.adjugate Qz i j) = Matrix.adjugate Q i j at hEntry
    rw [hEntry]
    simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have ha : (-1 : F) ^ a * (-1 : F) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hz : (z ^ N : F) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hScalar : (z ^ N)⁻¹ * ((-1 : F) ^ a * Q.det) = 1 := by
    rw [hDet, ← mul_assoc ((-1 : F) ^ a), ha, one_mul, inv_mul_cancel₀ hz]
  refine ⟨N, Qz, Pz, hMap, ?_, ?_⟩
  · change Q * P = 1
    rw [hP, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, smul_smul, mul_assoc, hScalar, one_smul]
  · change P * Q = 1
    rw [hP, Matrix.smul_mul, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, smul_smul, mul_assoc, hScalar, one_smul]

end EValuesFactorization
