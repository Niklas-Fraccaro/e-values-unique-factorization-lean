import EValuesFactorization.PrincipalSimpleRootCoordinate
import EValuesFactorization.RankOneDiagonal
import WideE.HopfLieMatrix

/-! The two simple-root matrices occupy opposite strict blocks in the principal weight order. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct
universe u

variable {k H : Type u} {L ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H

set_option maxHeartbeats 1500000 in
/-- The positive and negative simple-root matrices have the two strict
supports, and the negative direction lies in the first principal filtration. -/
theorem actualSimpleRoot_blockSupport
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (i : b.support) (r : C.root) (hr : (Φ).root r = -(Φ).root i.val)
    (e f : L) (he : e ∈ rootVectorSpace i.val) (hf : f ∈ rootVectorSpace r) :
    (∀ j l, ¬w l < w j → hopfLieMatrix U.val (F e) j l = 0) ∧
    (∀ j l, ¬w j < w l → hopfLieMatrix U.val (F f) j l = 0) ∧
    hopfLieMatrix U.val (F f) ∈ kostantWeightFiltration (k := k)
      (hopfLieMatrix U.val (F (principalCartanElement b : L))) 1 := by
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let h := principalCartanElement b
  have hr' : (Φ).root r h = -(2 : k) := by
    rw [hr, LinearMap.neg_apply, principalCartanElement_simpleRoot b i]
  have hE : ⁅Matrix.diagonal (fun j => (w j : k)), ρ e⁆ = ((2 : ℤ) : k) • ρ e := by
    have hLie : ⁅(h : L), e⁆ = (2 : k) • e :=
      (lie_eq_smul_of_mem_rootSpace he h).trans
        (congrArg (fun x : k => x • e) (principalCartanElement_simpleRoot b i))
    rw [← hDiag]
    change ⁅ρ (h : L), ρ e⁆ = _
    rw [← LieHom.map_lie, hLie, LieHom.map_smul, Int.cast_ofNat]
  have hF : ⁅Matrix.diagonal (fun j => (w j : k)), ρ f⁆ = ((-2 : ℤ) : k) • ρ f := by
    have hLie : ⁅(h : L), f⁆ = (-(2 : k)) • f :=
      (lie_eq_smul_of_mem_rootSpace hf h).trans (congrArg (fun x : k => x • f) hr')
    rw [← hDiag]
    change ⁅ρ (h : L), ρ f⁆ = _
    rw [← LieHom.map_lie, hLie, LieHom.map_smul, Int.cast_neg, Int.cast_ofNat]
  have hEs (j l : ι) (hjl : ¬w l < w j) : ρ e j l = 0 := by
    by_cases hn : ρ e j l = 0
    · exact hn
    · have hDiff := weightDifference_of_diagonalBracket_entry_ne_zero w (ρ e) 2 hE j l hn
      omega
  have hFs (j l : ι) (hjl : ¬w j < w l) : ρ f j l = 0 := by
    by_cases hn : ρ f j l = 0
    · exact hn
    · have hDiff := weightDifference_of_diagonalBracket_entry_ne_zero w (ρ f) (-2) hF j l hn
      omega
  refine ⟨hEs, hFs, ?_⟩
  change ρ f ∈ kostantWeightFiltration (k := k) (ρ (h : L)) 1
  apply negativeEvenWeightSpace_le_filtration (ρ (h : L)) (le_refl 1)
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅ρ (h : L), ρ f⁆ = (((-(2 : ℤ) * ((1 : ℕ) : ℤ)) : ℤ) : k) • ρ f
  rw [show ρ (h : L) = _ from hDiag]
  simpa only [Nat.cast_one, mul_one] using hF

end

end EValuesFactorization
