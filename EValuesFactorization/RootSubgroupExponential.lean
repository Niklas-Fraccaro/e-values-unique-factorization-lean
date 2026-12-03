import WideE.BlockExponential
import WideE.HopfLieMatrixAdjoint

/-! Strict triangular tangent directions give algebraic one-parameter subgroups. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit
open scoped Matrix Polynomial TensorProduct

variable {k H ι β : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]

/-- Every strict block tangent direction integrates to a polynomial additive
one-parameter subgroup of the actual block unitriangular subgroup. -/
theorem exists_additiveMatrixSubgroup_of_strictBlocks
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (x : HopfLieVector k H k)
    (hX : ∀ i j, ¬w i < w j → hopfCotangentMatrix U.val x i j = 0) :
    ∃ γ : H →ₐ[k] k[X],
      BlockUnitriangular w (U.val.map γ) ∧
      (∀ r s : k, (Polynomial.aeval (r + s)).comp γ =
          hopfPointMul ((Polynomial.aeval r).comp γ) ((Polynomial.aeval s).comp γ)) ∧
      ∀ t : k, U.val.map ((Polynomial.aeval t).comp γ) =
        IsNilpotent.exp (t • hopfCotangentMatrix U.val x) := by
  let D := hopfLieVectorInvariantDerivations x
  let N := hopfCotangentMatrix U.val x
  have hN : IsNilpotent N := isNilpotent_of_strictBlockTriangular w N hX
  have hD : matrixDerivative D.val U.val = U.val * (algebraMap k H).mapMatrix N := by
    apply Matrix.ext
    intro i j
    change D.val (U.val i j) = ∑ l, U.val i l * algebraMap k H (N l j)
    have h : N = hopfLieMatrix U.val D := (hopfLieMatrix_invariantDerivations U.val x).symm
    rw [h]
    exact hopfInvariantDerivation_matrixCoefficient U.val hΔ D i j
  have hOne : U.val.map (Bialgebra.counitAlgHom k H) = 1 :=
    Matrix.ext fun i j => (hε i j).trans Matrix.one_apply.symm
  obtain ⟨γ, hγ, _⟩ := exists_hopfPolynomialPoint_matrixExponential U.val hGen hOne D.val N hN hD
  have he (t : k) : U.val.map ((Polynomial.aeval t).comp γ) = IsNilpotent.exp (t • N) := by
    change (U.val.map γ).map (Polynomial.aeval t) = _
    rw [hγ, polynomialMatrixExponential_eval N hN]
  refine ⟨γ, hγ.symm ▸ polynomialMatrixExponential_blockUnitriangular w N hX, ?_, he⟩
  intro r s
  let p := (Polynomial.aeval r).comp γ
  let q := (Polynomial.aeval s).comp γ
  letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
  let ρ := hopfPointMatrix (A := k) U hΔ hε
  have hMul : U.val.map (hopfPointMul p q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul ρ p q)
  have hCom : Commute (r • N) (s • N) := ((Commute.refl N).smul_left r).smul_right s
  have hEq : U.val.map ((Polynomial.aeval (r + s)).comp γ) = U.val.map (hopfPointMul p q) := by
    rw [he, hMul, add_smul, IsNilpotent.exp_add_of_commute hCom (hN.smul r) (hN.smul s)]
    exact congrArg₂ (· * ·) (he r).symm (he s).symm
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrArg (fun M : Matrix ι ι k => M i j) hEq

end

end EValuesFactorization
