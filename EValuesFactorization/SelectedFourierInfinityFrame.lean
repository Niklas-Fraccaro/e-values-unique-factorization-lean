import EValuesFactorization.SelectedFourierInfinityScalars
import EValuesFactorization.InfinityPhaseJetFrame
import EValuesFactorization.FormalInfinityCoefficientFrameUnit
import ActualFourierLeadingMonomial

/-! The selected origin system has a full formal infinity frame in the phase ring. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix BigOperators

namespace EValuesFactorization

variable {K α : Type*} [Field K] [CharZero K]

local notation "L" => LaurentSeries K
local notation "B" => Polynomial L
local notation "Λ" => (α →₀ ℤ)
local notation "P" => LaurentLattice α B

local instance (priority := 2500) selectedFourierInfinityFrameGround : Module K B := Algebra.toModule
attribute [local instance 2500] AddMonoidAlgebra.module Finsupp.module Matrix.smul Matrix.module

omit [CharZero K] in
private theorem single_smul_phase (a : Λ) (c : K) (f : B) :
    (AddMonoidAlgebra.single a (c • f) : P) = c • AddMonoidAlgebra.single a f := by
  let e : B →ₐ[K] P := AddMonoidAlgebra.singleZeroAlgHom
  rw [Algebra.smul_def, Algebra.smul_def, ← e.commutes c]
  change _ = (AddMonoidAlgebra.single 0 (algebraMap K B c) : P) * _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
omit [CharZero K] in
private theorem phaseScalarConstants_of_fullIndependence
    (wt : Λ →+ K) (hwt : Function.Injective wt) (phase : Fin n → Λ) (v : Fin n → B)
    (hIndependent : ∀ c : Fin n → K,
      (∑ j, c j • (AddMonoidAlgebra.single (phase j) (v j) : P)) = 0 → ∀ j, c j = 0)
    (a : K) (s : Finset (Fin n)) (c : Fin n → K)
    (hSup : ∀ j ∈ s, c j ≠ 0 → wt (phase j) = a)
    (hZero : ∑ j ∈ s, c j • v j = 0) : ∀ j ∈ s, c j = 0 := by
  classical
  intro j hj
  by_contra hc
  let d (i : Fin n) := if i ∈ s then c i else 0
  have hD (i : Fin n) (hi : i ∉ s) : d i = 0 := if_neg hi
  have hSubset : (∑ i ∈ s, d i • (AddMonoidAlgebra.single (phase i) (v i) : P)) =
      ∑ i, d i • (AddMonoidAlgebra.single (phase i) (v i) : P) :=
    Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [hD i hi, zero_smul])
  have hsum : (∑ i, d i • (AddMonoidAlgebra.single (phase i) (v i) : P)) =
      ∑ i ∈ s, c i • AddMonoidAlgebra.single (phase j) (v i) := by
    rw [← hSubset]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [d]
    rw [if_pos hi]
    by_cases h : c i = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hwt ((hSup i hi h).trans (hSup j hj hc).symm)]
  have hsum0 : (∑ i, d i • (AddMonoidAlgebra.single (phase i) (v i) : P)) = 0 := by
    rw [hsum]
    simp_rw [← single_smul_phase]
    let e : B →+ P := AddMonoidAlgebra.singleAddHom (phase j)
    change (∑ i ∈ s, e (c i • v i)) = _
    rw [← map_sum e, hZero, map_zero]
  exact hc ((if_pos hj).symm.trans (hIndependent d hsum0 j))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The literal derivative jets give a unit horizontal matrix in the phase
ring, with no passage to its fraction field in the output. -/
theorem exists_infinityPhaseJetFrame_of_scalarSolutions (n l q : ℕ) (hq : 0 < q)
    (wt : Λ →+ K) (hwt : Function.Injective wt) (phase : Fin n → Λ) (c : K)
    (f : Fin (n + 1) → K[X]) (hc : c ≠ 0) (hLead : f (Fin.last n) = Polynomial.monomial l c)
    (v : Fin n → B) (hScalar : ∀ j, formalInfinityScalarAction q wt n f
      (AddMonoidAlgebra.single (phase j) (v j)) = 0)
    (hIndependent : ∀ c : Fin n → K,
      (∑ j, c j • (AddMonoidAlgebra.single (phase j) (v j) : P)) = 0 → ∀ j, c j = 0) :
    ∃ Y : (Matrix (Fin n) (Fin n) P)ˣ,
      matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) wt) Y.val =
        (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix
          (((finiteLaurentOrdinaryCompanion n l c f).map (infinityLaurentEvaluation q hq)).map
            Polynomial.C) * Y.val := by
  classical
  let A := (finiteLaurentOrdinaryCompanion n l c f).map (infinityLaurentEvaluation q hq)
  let D := formalInfinityLaurentLogDerivation (k := K) q
  let V : Matrix (Fin n) (Fin n) B := fun i j =>
    (fun g => D g + wt (phase j) • g)^[i.val] (v j)
  have hV : matrixDerivative D V = A.map Polynomial.C * V -
      V * Matrix.diagonal (fun j => algebraMap K B (wt (phase j))) :=
    infinityPhaseJet_coefficientEquation q hq wt phase l c f hc hLead v hScalar
  have hInv : IsUnit V := by
    apply isUnit_formalInfinityCoefficientFrame_of_phaseIndependence q hq n A (fun j => wt (phase j)) V hV
    intro a s coef hSup hEq j hj
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    apply phaseScalarConstants_of_fullIndependence wt hwt phase v hIndependent a s coef hSup _ j hj
    exact hEq ⟨0, hn⟩
  obtain ⟨V', hV'⟩ := hInv
  let e : B →+* P := AddMonoidAlgebra.singleZeroRingHom
  let E (j : Fin n) : Pˣ :=
    ⟨AddMonoidAlgebra.single (phase j) 1, AddMonoidAlgebra.single (-phase j) 1,
      by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl,
      by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl⟩
  let Z : (Matrix (Fin n) (Fin n) P)ˣ :=
    ⟨Matrix.diagonal (fun j => (E j).val), Matrix.diagonal (fun j => (E j).inv),
      by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.val_inv, Matrix.diagonal_one],
      by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.inv_val, Matrix.diagonal_one]⟩
  let Y := Units.map e.mapMatrix.toMonoidHom V' * Z
  have hY (i j : Fin n) : Y.val i j = AddMonoidAlgebra.single (phase j) (V i j) := by
    change (e.mapMatrix V'.val * Matrix.diagonal (fun j => (E j).val)) i j = _
    rw [hV', Matrix.mul_diagonal]
    change AddMonoidAlgebra.single 0 (V i j) * AddMonoidAlgebra.single (phase j) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  refine ⟨Y, ?_⟩
  apply Matrix.ext
  intro i j
  change phaseDerivation D wt (Y.val i j) = (e.mapMatrix (A.map Polynomial.C) * Y.val) i j
  simp only [Matrix.mul_apply, hY, phaseDerivation_single, RingHom.mapMatrix_apply, Matrix.map_apply]
  change AddMonoidAlgebra.single (phase j) (D (V i j) + wt (phase j) • V i j) =
    ∑ k, AddMonoidAlgebra.single 0 (Polynomial.C (A i k)) * AddMonoidAlgebra.single (phase j) (V k j)
  simp only [AddMonoidAlgebra.single_mul_single, zero_add]
  let z : B →+ P := AddMonoidAlgebra.singleAddHom (phase j)
  change z _ = ∑ k, z _
  rw [← map_sum z]
  apply congrArg z
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hV
  simp only [matrixDerivative_apply, Matrix.sub_apply, Matrix.mul_diagonal] at h
  rw [h, Algebra.smul_def, mul_comm (algebraMap K B _), sub_add_cancel]
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The exact selected Fourier tuple has a unit frame at infinity for the
ordinary Laurent connection of its origin arithmetic frame. -/
theorem exists_selectedFourierInfinityFrame
    (k : Subfield ℂ) [IsAlgClosed k] (r : ℕ) (p : Fin (r + 1) → Polynomial k)
    (hTop : p (Fin.last r) ≠ 0) (hReg : ReciprocalRegularSingularBounds r p)
    (hPhase : ∀ a, BorelReciprocalPhaseFaceData r p a) :
    let b := ordinaryReflectionTuple r p
    let d := reciprocalCommonDegree r b
    let n := reciprocalSourceDegree r d b
    let T := reciprocalSourceArray r d b
    let c := stage61_fourierCorner T
    let F := stage53_fourierCoeff T
    ∃ (q : ℕ) (hq : 0 < q) (m : ℕ)
      (wt : (Fin m →₀ ℤ) →+ k)
      (Y : (Matrix (Fin n) (Fin n) (LaurentLattice (Fin m) (Polynomial (LaurentSeries k))))ˣ),
      Function.Injective wt ∧
      matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) wt) Y.val =
        (AddMonoidAlgebra.singleZeroRingHom : Polynomial (LaurentSeries k) →+*
          LaurentLattice (Fin m) (Polynomial (LaurentSeries k))).mapMatrix
          ((((LaurentPolynomial.T (-1) : LaurentPolynomial k) • stage28_laurentCompanion k n r c F).map
            (infinityLaurentEvaluation q hq)).map Polynomial.C) * Y.val := by
  let b := ordinaryReflectionTuple r p
  let d := reciprocalCommonDegree r b
  let n := reciprocalSourceDegree r d b
  let T := reciprocalSourceArray r d b
  let F := stage53_fourierCoeff T
  obtain ⟨hbTop, hbReg⟩ := (ordinaryReflectionTuple_last_and_valuation_iff r p).mpr ⟨hTop, hReg⟩
  have hCorner : T (Fin.last r) (Fin.last n) ≠ 0 := reciprocalSourceArray_corner_ne_zero r b hbTop hbReg
  have hFinite : Stage56FiniteFuchs T := reciprocalSourceArray_finiteFuchs r b hbTop hbReg
  obtain ⟨q, hq, m, wt, phase, v, hwt, hScalar, hInd⟩ :=
    exists_selectedFourierInfinity_scalarSolutions r p hTop hReg hPhase
  obtain ⟨Y, hY⟩ := exists_infinityPhaseJetFrame_of_scalarSolutions n r q hq
    wt hwt phase (stage61_fourierCorner T) F (stage61_fourierCorner_ne_zero T hCorner)
    (actualFourier_leading_monomial T hFinite) v hScalar hInd
  rw [finiteLaurentOrdinaryCompanion_eq] at hY
  exact ⟨q, hq, m, wt, Y, hwt, hY⟩

end EValuesFactorization
