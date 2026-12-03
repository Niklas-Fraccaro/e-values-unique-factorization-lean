import EValuesFactorization.EquivariantRootExponential
import EValuesFactorization.RankOneDiagonal
import WideE.BlockExponential

/-! Strictness of a transported logarithm gives an actual point of the strict block subgroup. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial TensorProduct

variable {k H ι η β : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LinearOrder β]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

omit [CommRing H] [HopfAlgebra k H] [Fintype η] [DecidableEq η] [LinearOrder β] in
/-- The scaled exponential of a direction of negative integral weight is
an upper block-unitriangular matrix for the chosen weight order. -/
theorem blockUnitriangular_exponential_of_negativeWeight
    (w : ι → ℤ) (X : Matrix ι ι k) (n : ℤ) (hn : n < 0)
    (hWeight : ⁅Matrix.diagonal (fun i => (w i : k)), X⁆ = (n : k) • X) (t : k) :
    BlockUnitriangular w (IsNilpotent.exp (t • X)) := by
  classical
  have hStrict (i j : ι) (hij : ¬w i < w j) : X i j = 0 := by
    by_contra hNZ
    have h := weightDifference_of_diagonalBracket_entry_ne_zero w X n hWeight i j hNZ
    omega
  have hNil : IsNilpotent X := isNilpotent_of_strictBlockTriangular w X hStrict
  have hB : BlockUnitriangular w ((polynomialMatrixExponential X).map (Polynomial.aeval t)) :=
    (polynomialMatrixExponential_blockUnitriangular w X hStrict).map (Polynomial.aeval t).toRingHom
  rwa [polynomialMatrixExponential_eval X hNil] at hB

set_option maxHeartbeats 1300000 in
/-- If the adjoint image of the logarithm has strict block support, then
conjugation of the corresponding point belongs to the closed block subgroup. -/
theorem blockUnitriangular_conjugate_of_exponentialPoint
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (p q : G) (D : g) (hD : IsNilpotent (hopfLieMatrix U.val D))
    (hq : U.val.map q = IsNilpotent.exp (hopfLieMatrix U.val D))
    (w : ι → β)
    (hStrict : ∀ i j, ¬w i < w j →
      hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p D) i j = 0) :
    letI : Group G := hopfPointGroup
    BlockUnitriangular w (U.val.map (p * q * p⁻¹)) := by
  letI : Group G := hopfPointGroup
  let Y := hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p D)
  have hY : IsNilpotent Y := isNilpotent_of_strictBlockTriangular w Y hStrict
  obtain ⟨γ, δ, hγ, hδ, hConj⟩ :=
    exists_equivariant_polynomialExponential c U hΔ hε hGen p D hD
  have hq' : q = (Polynomial.aeval (1 : k)).comp γ := by
    have hMat : U.val.map q = U.val.map ((Polynomial.aeval (1 : k)).comp γ) := by
      rw [hq, hγ, one_smul]
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun M : Matrix ι ι k => M i j) hMat
  have hAt : U.val.map (p * q * p⁻¹) = IsNilpotent.exp Y := by
    rw [hq', ← hConj 1, hδ, one_smul]
  have hExp : BlockUnitriangular w ((polynomialMatrixExponential Y).map (Polynomial.aeval (1 : k))) :=
    (polynomialMatrixExponential_blockUnitriangular w Y hStrict).map (Polynomial.aeval (1 : k)).toRingHom
  rw [hAt, ← one_smul k Y, ← polynomialMatrixExponential_eval Y hY]
  exact hExp

end

end EValuesFactorization
