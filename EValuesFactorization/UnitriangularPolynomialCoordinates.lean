import EValuesFactorization.UnitriangularLinearCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial coordinates on the underlying variety of a unitriangular group. -/

namespace EValuesFactorization.UnitriangularHopfPresentation

noncomputable section

open Function WideE
open scoped Matrix BigOperators

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {n d : ℕ} (P : UnitriangularHopfPresentation k H n)

local notation "𝔤" => hopfInvariantDerivations k H

omit [CharZero k] in
/-- Polynomial evaluation at logarithmic coordinate functions. -/
def logarithmPolynomialMap (P₀ : UnitriangularHopfPresentation k H n) (B₀ : Basis (Fin d) k 𝔤) :
    MvPolynomial (Fin d) k →ₐ[k] H :=
  MvPolynomial.aeval (fun i : Fin d => P₀.logarithmCoordinates (B₀.coord i))

theorem logarithmPolynomialMap_eval (B : Basis (Fin d) k 𝔤) (p : H →ₐ[k] k) :
    p.comp (P.logarithmPolynomialMap B) = MvPolynomial.aeval (fun i : Fin d => B.coord i (P.logarithm p)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, logarithmPolynomialMap, MvPolynomial.aeval_X, P.logarithmCoordinates_eval]

theorem logarithmPolynomialMap_injective (B : Basis (Fin d) k 𝔤) :
    Injective (P.logarithmPolynomialMap B) := by
  intro x y he
  apply MvPolynomial.funext
  intro w
  let R : (Fin d →₀ k) ≃ (Fin d → k) := Finsupp.equivFunOnFinite
  let D := B.repr.symm (R.symm w)
  obtain ⟨p, hp⟩ := P.logarithm_surjective D
  have hCoord (i : Fin d) : B.coord i (P.logarithm p) = w i := by
    rw [hp]
    change (B.repr (B.repr.symm (R.symm w))) i = w i
    rw [LinearEquiv.apply_symm_apply]
    exact congrFun (R.apply_symm_apply w) i
  have hEval := P.logarithmPolynomialMap_eval B p
  rw [funext hCoord] at hEval
  change MvPolynomial.aeval w x = MvPolynomial.aeval w y
  rw [← hEval]
  exact congrArg p he

omit [CharZero k] in
private def universalLieMatrix (P₀ : UnitriangularHopfPresentation k H n) (B₀ : Basis (Fin d) k 𝔤) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) k) :=
  ∑ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) k) •
    (hopfLieMatrix P₀.matrix.val (B₀ r)).map (MvPolynomial.C : k →+* MvPolynomial (Fin d) k)

omit [CharZero k] in
private theorem universalLieMatrix_nilpotent (B : Basis (Fin d) k 𝔤) :
    IsNilpotent (P.universalLieMatrix B) := by
  apply isNilpotent_of_strictBlockTriangular id
  intro i j hij
  change ¬i < j at hij
  simp only [universalLieMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    P.tangentMatrix_strictUpper _ i j hij, map_zero, smul_zero, Finset.sum_const_zero]

omit [CharZero k] in
private theorem universalLieMatrix_eval (B : Basis (Fin d) k 𝔤) (D : 𝔤) :
    (P.universalLieMatrix B).map (MvPolynomial.aeval (fun i : Fin d => B.coord i D)) =
      hopfLieMatrix P.matrix.val D := by
  let L := (hopfLieMatrixHom P.matrix.val P.comul).toLinearMap
  let e : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval (fun i => B.coord i D)
  calc
    _ = ∑ r, (B.coord r D) • L (B r) := by
      ext i j
      change e ((P.universalLieMatrix B) i j) = _
      simp only [universalLieMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, e]
      rfl
    _ = _ := by
      have h := congrArg L (B.sum_repr D)
      simp only [map_sum, map_smul] at h
      exact h

variable [IsAlgClosed k]

/-- The finite exponential expresses every original generator in logarithmic coordinates. -/
theorem logarithmPolynomialMap_surjective (B : Basis (Fin d) k 𝔤) :
    Surjective (P.logarithmPolynomialMap B) := by
  letI : Algebra.FiniteType k H := P.finiteType
  letI : IsReduced H := hopfIsReduced_of_charZero k H
  let φ := P.logarithmPolynomialMap B
  let E := IsNilpotent.exp (P.universalLieMatrix B)
  have hGenerator (i j : Fin n) : φ (E i j) = P.matrix.val i j := by
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_eq_zero_at_points (k := k)
    intro p
    rw [map_sub]
    apply sub_eq_zero.mpr
    change (p.comp φ) (E i j) = p (P.matrix.val i j)
    rw [P.logarithmPolynomialMap_eval B p]
    let e : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval (fun r => B.coord r (P.logarithm p))
    have hMat : E.map e = IsNilpotent.exp (hopfLieMatrix P.matrix.val (P.logarithm p)) := by
      calc
        _ = IsNilpotent.exp ((P.universalLieMatrix B).map e) :=
          IsNilpotent.map_exp (P.universalLieMatrix_nilpotent B) e.toRingHom.mapMatrix
        _ = _ := congrArg IsNilpotent.exp (P.universalLieMatrix_eval B (P.logarithm p))
    exact congrArg (fun M : Matrix (Fin n) (Fin n) k => M i j)
      (hMat.trans (P.pointMatrix_eq_exp_logarithm p).symm)
  apply (AlgHom.range_eq_top φ).mp
  apply top_unique
  rw [← P.generates]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨E i j, hGenerator i j⟩

/-- The logarithm is an isomorphism of varieties with the affine Lie space. -/
def logarithmPolynomialEquiv (P₀ : UnitriangularHopfPresentation k H n) (B₀ : Basis (Fin d) k 𝔤) :
    MvPolynomial (Fin d) k ≃ₐ[k] H :=
  AlgEquiv.ofBijective (P₀.logarithmPolynomialMap B₀)
    ⟨P₀.logarithmPolynomialMap_injective B₀, P₀.logarithmPolynomialMap_surjective B₀⟩

@[simp] theorem logarithmPolynomialEquiv_X (B : Basis (Fin d) k 𝔤) (i : Fin d) :
    P.logarithmPolynomialEquiv B (MvPolynomial.X i) = P.logarithmCoordinates (B.coord i) := by
  change P.logarithmPolynomialMap B (MvPolynomial.X i) = _
  rw [logarithmPolynomialMap, MvPolynomial.aeval_X]

end

end EValuesFactorization.UnitriangularHopfPresentation
