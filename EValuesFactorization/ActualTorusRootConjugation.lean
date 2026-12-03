import EValuesFactorization.ActualTorusRootCharacter
import WideE.HopfPointGroup
import WideE.HopfMatrixExponential
import Mathlib.Algebra.Ring.Action.ConjAct

/-! The literal torus moves through a polynomial root point by its inverse root character. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

variable {k J H W ι : Type*} [Field k] [CharZero k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup W] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι J
local notation "G" => (H →ₐ[k] J)
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 2100000 in
/-- On a diagonal torus point, moving a simple root factor to the right
scales its parameter by the inverse of the associated root character. -/
theorem rootPolynomial_mul_torusPoint_of_character
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (d : ι → W) (π : H →ₐc[k] diagonalWeightAlgebra k d)
    (hTorus : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (X : Matrix ι ι k) (hX : IsNilpotent (X.map (algebraMap k J)))
    (χ : diagonalCharacterLattice d)
    (hχ : ∀ i j, X i j ≠ 0 → diagonalCharacter d i - diagonalCharacter d j = χ)
    (γ : H →ₐ[k] k[X])
    (hγ : ∀ s : J, U.val.map ((Polynomial.aeval s).comp γ) =
      exp (s • X.map (algebraMap k J)))
    (D : diagonalWeightAlgebra k d →ₐ[k] J) (t : J) :
    let p := D.comp (π : H →ₐ[k] diagonalWeightAlgebra k d)
    let s := D (MonoidAlgebra.of k _ (Multiplicative.ofAdd (-χ)))
    hopfPointMul ((Polynomial.aeval t).comp γ) p =
      hopfPointMul p ((Polynomial.aeval (s * t)).comp γ) := by
  letI : Group G := hopfPointGroup
  let p := D.comp (π : H →ₐ[k] diagonalWeightAlgebra k d)
  let s := D (MonoidAlgebra.of k _ (Multiplicative.ofAdd (-χ)))
  let P := hopfPointMatrix (A := J) U hΔ hε
  let B := P p
  let N := X.map (algebraMap k J)
  let v (i : ι) := D (diagonalWeightMonomial k d i)
  have hB : B.val = Matrix.diagonal v := by
    apply Matrix.ext
    intro i j
    change D (π (U.val i j)) = _
    rw [hTorus, Matrix.diagonal_apply]
    split_ifs with h
    · rfl
    · exact map_zero D
  have hWeight (i j : ι) (hij : N i j ≠ 0) : v j = s * v i := by
    have hXij : X i j ≠ 0 := fun h => hij (by simp [N, h])
    have hSum : -χ + diagonalCharacter d i = diagonalCharacter d j := by
      rw [← hχ i j hXij]
      abel
    let μ : Multiplicative (diagonalCharacterLattice d) →* diagonalWeightAlgebra k d :=
      MonoidAlgebra.of k _
    change D (μ (Multiplicative.ofAdd (diagonalCharacter d j))) =
      D (μ (Multiplicative.ofAdd (-χ))) * D (μ (Multiplicative.ofAdd (diagonalCharacter d i)))
    rw [← map_mul D, ← map_mul μ]
    exact congrArg (fun x => D (μ (Multiplicative.ofAdd x))) hSum.symm
  have hLinear : (t • N) * B.val = B.val * ((s * t) • N) := by
    rw [hB]
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : N i j = 0
    · simp [h]
    · rw [smul_eq_mul, smul_eq_mul, hWeight i j h]
      ring
  let a := MulSemiringAction.toRingHom (ConjAct Matˣ) Mat (ConjAct.toConjAct B⁻¹)
  have hConj : a (t • N) = (s * t) • N := by
    change B.inv * (t • N) * B.val = _
    rw [mul_assoc, hLinear, ← mul_assoc, B.inv_val, one_mul]
  have hExp : B.inv * exp (t • N) * B.val = exp ((s * t) • N) := by
    change a (exp (t • N)) = _
    rw [IsNilpotent.map_exp (hX.smul t), hConj]
  have hSwap : exp (t • N) * B.val = B.val * exp ((s * t) • N) := by
    rw [← hExp, ← mul_assoc, ← mul_assoc, B.val_inv, one_mul]
  let x (r : J) := (Polynomial.aeval r).comp γ
  have hx (r : J) : U.val.map (x r) = exp (r • N) := hγ r
  have hMul (p q : G) : U.val.map (p * q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul P p q)
  have hMatrix : U.val.map (x t * p) = U.val.map (p * x (s * t)) := by
    rw [hMul, hMul, hx, hx]
    exact hSwap
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrArg (fun M : Mat => M i j) hMatrix

end

end EValuesFactorization
