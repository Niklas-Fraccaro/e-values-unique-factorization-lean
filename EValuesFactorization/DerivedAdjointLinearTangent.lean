import EValuesFactorization.DerivedAdjointRegularAction
import EValuesFactorization.DerivedAdjointTangent

/-! Differentiation of the regular derived adjoint coefficients gives
the corresponding linear coefficients of the actual Lie bracket. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

universe u

variable {k H : Type u} {ι : Type} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1300000 in
private theorem matrix_tangent_of_representation {ν η : Type} [Fintype ν] [DecidableEq ν]
    [Fintype η] [DecidableEq η]
    (U : FiniteHopfMatrix k H ν) (hU : U.Generates) (b : Basis η k (HopfCotangent k H))
    (M : DerivedAdjointMatrixImage k H ι)
    (x : 𝔤) (i j : ι) :
    hopfLieMatrix M.matrix x i j =
      M.basis.coord i (⟨⁅x, (M.basis j).val⁆, (𝔰).lie_mem (M.basis j).property⟩ : 𝔰) := by
  obtain ⟨c, hc, hPoint, _⟩ :=
    exists_hopfDerivedAdjointHopfImage U.matrix U.comul U.counit hU b M.basis
  let A := conjugationCoordinateMatrix c (fun j => hopfLieMatrixHom U.matrix.val U.comul (M.basis j).val) U.matrix
  have hA : M.matrix = A := by
    apply Matrix.ext
    intro r s
    apply Classical.byContradiction
    intro h
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr h)
    let e := hopfAdjointInvariantDerivationsLieEquiv b U.matrix U.comul U.counit hU p
    have hAdj : derivedLieRestriction (M.adjoint p) (M.basis s) =
        derivedLieRestriction e.toLieHom (M.basis s) := by
      apply Subtype.ext
      exact (M.adjoint_apply p (M.basis s).val).trans
        (hopfAdjointInvariantDerivationsLieEquiv_apply b U.matrix U.comul U.counit hU p (M.basis s).val).symm
    have he := congrArg (fun Z : Matrix ι ι k => Z r s) (M.matrix_apply p)
    have hev : p (M.matrix r s) = M.basis.coord r (derivedLieRestriction (M.adjoint p) (M.basis s)) :=
      he.trans (LinearMap.toMatrix_apply M.basis M.basis (derivedLieRestriction (M.adjoint p)) r s)
    apply hp
    rw [map_sub]
    exact sub_eq_zero.mpr (hev.trans ((congrArg (M.basis.coord r) hAdj).trans (hPoint p r s).symm))
  rw [hA]
  exact derivedAdjointCoordinateMatrix_tangent U.matrix U.comul U.counit M.basis c hc x i j

/-- The literal matrix of any chosen model has differential equal to
the matrix of the bracket. -/
theorem matrix_tangent (M : DerivedAdjointMatrixImage k H ι)
    (x : 𝔤) (i j : ι) :
    hopfLieMatrix M.matrix x i j =
      M.basis.coord i (⟨⁅x, (M.basis j).val⁆, (𝔰).lie_mem (M.basis j).property⟩ : 𝔰) := by
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let b := Module.finBasis k (HopfCotangent k H)
  obtain ⟨_, U, hU⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := H)
  exact matrix_tangent_of_representation U hU b M x i j

/-- The literal regular coefficient differentiates to the selected
linear functional on the bracket with the original ambient tangent. -/
theorem linearCoefficient_tangent (M : DerivedAdjointMatrixImage k H ι)
    (ℓ : Module.Dual k 𝔰) (y : 𝔰) (x : 𝔤) :
    Bialgebra.counitAlgHom k H (x.val (M.linearCoefficient ℓ y)) =
      ℓ (⟨⁅x, y.val⁆, (𝔰).lie_mem y.property⟩ : 𝔰) := by
  let ε := Bialgebra.counitAlgHom k H
  let d := ε.toLinearMap.comp x.val.toLinearMap
  let t : 𝔰 →ₗ[k] 𝔰 :=
    ((LieAlgebra.ad k 𝔤 x).comp (𝔰).toSubmodule.subtype).codRestrict
      (𝔰).toSubmodule fun z => (𝔰).lie_mem z.property
  let b := M.basis
  have hScal (a : k) (v : H) : d (algebraMap k H a * v) = a * d v := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hEntry (i j : ι) : d (M.matrix i j) = b.repr (t (b j)) i := by
    change hopfLieMatrix M.matrix x i j = _
    exact M.matrix_tangent x i j
  have hRow (i : ι) :
      d (∑ j, algebraMap k H (b.repr y j) * M.matrix i j) = b.repr (t y) i := by
    simp only [map_sum, hScal, hEntry]
    have h := congrArg ((b.coord i).comp t) (b.sum_repr y)
    simpa only [LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using h
  change d (∑ i, algebraMap k H (ℓ (b i)) *
    ∑ j, algebraMap k H (b.repr y j) * M.matrix i j) = ℓ (t y)
  simp only [map_sum, hScal, hRow]
  have h := congrArg ℓ (b.sum_repr (t y))
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

end
end EValuesFactorization.DerivedAdjointMatrixImage
