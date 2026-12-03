import EValuesFactorization.ActualOppositeCellSpecialization
import EValuesFactorization.CartanCorootPairing

/-! The simple boundary curve specializes to the actual Weyl point and has the literal Cartan cocharacter. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H W : Type u} {L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup W]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2400000 in
/-- The literal simple boundary curve has its Weyl point as its center. At
nonzero parameters its Gauss torus factor is the cocharacter whose pairing
is determined by the actual opposite coroot. -/
theorem exists_actualSimpleGaussBoundaryCurve
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (i : b.support) (R : ActualBruhatRootFamily c U hΔ hε hGen F i.val)
    (d : ι → W) (π : H →ₐ[k] diagonalWeightAlgebra k d)
    (hπ : ∀ j l, π (U.val j l) = if j = l then diagonalWeightMonomial k d j else 0)
    (ν : diagonalCharacterLattice d →+ ℤ)
    (hν : ∀ j, (ν (diagonalCharacter d j) : k) = hopfLieMatrix U.val (F (-(Φ).coroot i.val : C)) j j) :
    letI : Group G := hopfPointGroup
    let n := R.negativePoint 1 * R.positivePoint (-1) * R.negativePoint 1
    ∃ γ : H →ₐ[k] k[X], (Polynomial.aeval (0 : k)).comp γ = n ∧
      ∀ t : kˣ, ∃ l r : G,
        BlockUnitriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) (U.val.map l) ∧
        BlockUnitriangular w (U.val.map r) ∧
        (Polynomial.aeval (t : k)).comp γ = l * (((laurentEvalAlg t).comp
          (diagonalWeightCocharacter d ν)).comp π) * r := by
  letI : Group G := hopfPointGroup
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let n := R.negativePoint 1 * R.positivePoint (-1) * R.negativePoint 1
  have hOne (z : C) :
      hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen ((1 : G)⁻¹) (F z) = F z := by
    rw [inv_one]
    change hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (Bialgebra.counitAlgHom k H) (F z) = F z
    rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfAdjoint_one_point c, E.apply_symm_apply]
  have hi : (Φ).root i.val ∈ AddSubmonoid.closure ((Φ).root '' b.support) :=
    AddSubmonoid.subset_closure ⟨i.val, i.prop, rfl⟩
  obtain ⟨γ₀, h₀, _, hGauss⟩ := exists_actual_oppositeCell_specialization_with_gauss
    c U hΔ hε hGen F b w hDiag i R 1 (LinearEquiv.refl k C) 1 hOne (fun _ _ => rfl) hi
  let p := (Polynomial.CAlgHom : k →ₐ[k] k[X]).comp n
  let γ := hopfPointMul p γ₀
  have hEval (t : k) : (Polynomial.aeval t).comp γ = n * ((Polynomial.aeval t).comp γ₀) := by
    have hConst : (Polynomial.aeval t).comp p = n := by
      apply AlgHom.ext
      intro a
      exact Polynomial.aeval_C _ _
    change (Polynomial.aeval t).comp (hopfPointMul p γ₀) = _
    rw [hopfPointMul_postcompose, hConst]
    rfl
  obtain ⟨w₀, hw₀, hz⟩ := R.coroot_weight
  have hW (j : ι) : ν (diagonalCharacter d j) = w₀ j := by
    have h : (ν (diagonalCharacter d j) : k) = (w₀ j : k) := by
      rw [hν, hw₀, Matrix.diagonal_apply_eq]
    exact Int.cast_injective h
  refine ⟨γ, by rw [hEval, h₀, mul_one], ?_⟩
  intro t
  obtain ⟨l, r, hl, hr, h⟩ := hGauss t
  have hz' := point_eq_diagonalWeightCocharacter_of_matrix U.val hGen d π hπ ν w₀ hW t (R.corootPoint t) (hz t)
  exact ⟨l, r, hl, hr, (hEval t).trans (h.trans (by rw [hz']))⟩

end

end EValuesFactorization
