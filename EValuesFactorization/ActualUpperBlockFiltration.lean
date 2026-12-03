import EValuesFactorization.ActualUpperBlockLogarithm
import EValuesFactorization.PrincipalRootFiltration
import WideE.NegativeWeightSubgroup

/-! Points of the literal upper subgroup are congruent to the identity in the principal filtration. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct
universe u

variable {k H : Type u} {L ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H

set_option maxHeartbeats 2400000 in
/-- The principal filtration controls the matrix of any point of the
literal strict upper quotient. -/
theorem actualUpperPoint_sub_one_mem_principalFiltration
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (p : H ⧸ blockUnitriangularIdeal w U.val →ₐ[k] k) :
    U.val.map (p.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val))) - 1 ∈
      kostantWeightFiltration (k := k) (hopfLieMatrix U.val (F (principalCartanElement b : L))) 1 := by
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let h := principalCartanElement b
  obtain ⟨v, hv, _, hMat⟩ :=
    exists_negativeRootLogarithm_of_actualUpper U hΔ hε hGen F b w hDiag hCompl p
  let N := {i : C.root // -(Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support)}
  have hSpan : (⨆ i : N, (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule) =
      kostantWeightFiltration (k := k) (h : L) 1 :=
    iSup_negativeRootSpaces_eq_principalWeightFiltration b
  rw [hSpan] at hv
  have hFil : ρ v ∈ kostantWeightFiltration (k := k) (ρ (h : L)) 1 :=
    lieHom_mem_kostantWeightFiltration ρ (h : L) hv
  rw [hMat]
  exact exp_sub_one_mem_kostantWeightFiltration _ (by decide : 0 < 1) hFil

end

end EValuesFactorization
