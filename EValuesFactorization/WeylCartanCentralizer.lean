import WideE.HopfAdjointLieEquiv
import WideE.WeightCentralizer
import Mathlib.Algebra.Ring.Action.ConjAct

/-! A Cartan normalizer transports its simultaneous centralizer into the principal diagonal blocks. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 1400000 in
/-- Conjugating a point that commutes with the Cartan matrices by a Cartan
normalizer keeps it in the block diagonal subgroup for the principal weights. -/
theorem cartanCentralizer_conjugate_blockDiagonal
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (C : LieSubalgebra k L) (h : C) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F h) = Matrix.diagonal (fun i => (w i : k)))
    (p q : G) (A : C ≃ₗ[k] C)
    (hCartan : ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F z) = F (A z))
    (hQ : ∀ z : C, Commute (U.val.map q) (hopfLieMatrix U.val (F z))) :
    letI : Group G := hopfPointGroup
    ∀ i j, w i ≠ w j → (U.val.map (p * q * p⁻¹)) i j = 0 := by
  letI : Group G := hopfPointGroup
  let π := hopfPointMatrix (A := k) U hΔ hε
  let P := π p
  let J := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let conj := MulSemiringAction.toRingHom (ConjAct (Matrix ι ι k)ˣ) (Matrix ι ι k) (ConjAct.toConjAct P)
  have hAdj₀ := hCartan (A.symm h)
  rw [A.apply_symm_apply] at hAdj₀
  have hAdj : conj (hopfLieMatrix U.val (F (A.symm h))) = hopfLieMatrix U.val (F h) := by
    rw [← hAdj₀, hopfAdjointInvariantDerivationsLieEquiv_apply, hopfLieMatrix_invariantDerivations,
      hopfCotangentMatrix_adjoint U hΔ hε p, ← hopfLieMatrix_invariantDerivations, J.apply_symm_apply]
    rfl
  have hP : U.val.map (p * q * p⁻¹) = conj (U.val.map q) := by
    change (π (p * q * p⁻¹)).val = _
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    rfl
  have hComm := (hQ (A.symm h)).map conj
  rw [← hP, hAdj, hDiag] at hComm
  exact (commute_weightDiagonal_iff w (fun z : ℤ => (z : k)) _
    (fun _ _ h => fun he => h (Int.cast_injective he))).mp hComm

end

end EValuesFactorization
