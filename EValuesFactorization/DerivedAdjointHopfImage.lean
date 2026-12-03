import EValuesFactorization.DerivedAdjointCoordinates
import EValuesFactorization.MatrixHopfCoordinateImage
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The literal Hopf coordinate image of the derived adjoint representation. -/

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

variable {k H ι η μ : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype μ] [DecidableEq μ]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1500000 in
/-- The literal derived adjoint coordinates of the original faithful
representation generate a Hopf subalgebra after including inverse coordinates.
Scalar points act on exactly the original derived Lie ideal. -/
theorem exists_hopfDerivedAdjointHopfImage (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (b : Basis η k (HopfCotangent k H)) (s : Basis μ k 𝔰) :
    let M := hopfLieMatrixHom U.val hΔ
    let v : μ → Matrix ι ι k := fun j => M (s j : 𝔤)
    ∃ c : μ → Matrix ι ι k →ₗ[k] k,
      (∀ i (y : 𝔰), c i (M y) = s.coord i y) ∧
      (∀ (p : H →ₐ[k] k) (i j : μ),
        p (conjugationCoordinateMatrix c v U i j) =
          s.coord i (derivedLieRestriction (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p).toLieHom
            (s j))) ∧
      IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) (conjugationCoordinateMatrix c v U)) := by
  let M := hopfLieMatrixHom U.val hΔ
  let v : μ → Matrix ι ι k := fun j => M (s j : 𝔤)
  obtain ⟨c, hCoord, hPoint⟩ := exists_hopfDerivedAdjointCoordinates U hΔ hε hGen b s
  let A := conjugationCoordinateMatrix c v U
  let Ad (p : H →ₐ[k] k) := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
  let f (p : H →ₐ[k] k) : 𝔰 →ₗ[k] 𝔰 := derivedLieRestriction (Ad p).toLieHom
  have hAd (p q : H →ₐ[k] k) (x : 𝔤) : Ad (hopfPointMul p q) x = Ad p (Ad q x) := by
    simp only [Ad, hopfAdjointInvariantDerivationsLieEquiv_apply, LinearEquiv.symm_apply_apply]
    exact congrArg hopfLieVectorInvariantDerivations (hopfAdjoint_mul b p q (hopfLieVectorInvariantDerivations.symm x))
  have hMul (p q : H →ₐ[k] k) : f (hopfPointMul p q) = (f p).comp (f q) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hAd p q x.val
  have hMatrix (p : H →ₐ[k] k) : A.map p = LinearMap.toMatrix s s (f p) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hPoint p i j
  refine ⟨c, hCoord, hPoint, matrixHopfCoordinateImage_isHopf A ?_ ?_⟩
  · intro a ha
    exact exists_algHom_ne_zero_of_finiteType (k := k) ha
  · intro p q
    rw [hMatrix, hMatrix, hMatrix, hMul]
    exact LinearMap.toMatrix_comp s s s (f p) (f q)

end EValuesFactorization
