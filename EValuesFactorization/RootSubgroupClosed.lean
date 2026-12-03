import EValuesFactorization.DerivativeClosedPolynomialImage
import EValuesFactorization.RootSubgroupExponential
import WideE.HopfPolynomialTangent
import WideE.LieMatrixCentralizer
import Mathlib.Algebra.Polynomial.Roots

/-! A nonzero root direction gives a closed additive subgroup. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped Matrix Polynomial TensorProduct

variable {k H ι β : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]

set_option maxHeartbeats 850000 in
/-- The polynomial one-parameter subgroup of a nonzero strict triangular
direction is a closed embedding, certified by surjectivity on coordinates. -/
theorem exists_closedAdditiveMatrixSubgroup_of_strictBlocks
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (x : HopfLieVector k H k) (hx : x ≠ 0)
    (hX : ∀ i j, ¬w i < w j → hopfCotangentMatrix U.val x i j = 0) :
    ∃ γ : H →ₐ[k] k[X], Surjective γ ∧ BlockUnitriangular w (U.val.map γ) ∧
      ∀ r s : k, (Polynomial.aeval (r + s)).comp γ =
          hopfPointMul ((Polynomial.aeval r).comp γ) ((Polynomial.aeval s).comp γ) := by
  classical
  let D := hopfLieVectorInvariantDerivations x
  let N := hopfCotangentMatrix U.val x
  have hN : IsNilpotent N := isNilpotent_of_strictBlockTriangular w N hX
  have hD : matrixDerivative D.val U.val = U.val * (algebraMap k H).mapMatrix N := by
    apply Matrix.ext
    intro i j
    change D.val (U.val i j) = ∑ l, U.val i l * algebraMap k H (N l j)
    rw [show N = hopfLieMatrix U.val D from (hopfLieMatrix_invariantDerivations U.val x).symm]
    exact hopfInvariantDerivation_matrixCoefficient U.val hΔ D i j
  obtain ⟨γ, hU, hAdd, hE⟩ := exists_additiveMatrixSubgroup_of_strictBlocks w U hΔ hε hGen x hX
  have hγ : U.val.map γ = polynomialMatrixExponential N := by
    apply Matrix.ext
    intro i j
    apply Polynomial.funext
    intro t
    rw [← Polynomial.coe_aeval_eq_eval]
    have h := (hE t).trans (polynomialMatrixExponential_eval N hN t).symm
    exact congrArg (fun M : Matrix ι ι k => M i j) h
  have hStable := polynomialExponential_intertwines_derivation U.val hGen D.val N hN hD γ hγ
  let ε := Bialgebra.counitAlgHom k H
  have hγ₀ : (Polynomial.aeval (0 : k)).comp γ = ε := by
    have hMat : U.val.map ((Polynomial.aeval (0 : k)).comp γ) = U.val.map ε := by
      rw [hE, zero_smul, IsNilpotent.exp_zero]
      exact Matrix.ext fun i j => Matrix.one_apply.trans (hε i j).symm
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun M : Matrix ι ι k => M i j) hMat
  have hN₀ : N ≠ 0 := by
    intro h
    apply hx (hopfCotangentMatrix_injective U.val hGen ?_)
    exact h.trans (Matrix.ext fun i j => by rfl)
  have hEntries : ¬∀ i j, N i j = 0 := fun h => hN₀ (Matrix.ext h)
  obtain ⟨i, hi⟩ := not_forall.mp hEntries
  obtain ⟨j, hEntry⟩ := not_forall.mp hi
  have hNonconstant : (γ (U.val i j)).natDegree ≠ 0 := by
    intro hDeg
    apply hEntry
    calc
      N i j = ε (D.val (U.val i j)) :=
        (hopfLieVectorInvariantDerivations_counit x _).symm
      _ = (Polynomial.aeval (0 : k)) ((γ (U.val i j)).derivative) := by
        rw [hStable]
        exact (DFunLike.congr_fun hγ₀ (D.val (U.val i j))).symm
      _ = 0 := by rw [Polynomial.derivative_of_natDegree_zero hDeg, map_zero]
  refine ⟨γ, surjective_polynomialMap_of_derivative_closed γ ?_ ⟨U.val i j, rfl⟩ hNonconstant, hU, hAdd⟩
  rintro p ⟨a, rfl⟩
  exact ⟨D.val a, (hStable a).symm⟩

end

end EValuesFactorization
