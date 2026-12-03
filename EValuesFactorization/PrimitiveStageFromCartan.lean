import EValuesFactorization.ActualPrimitiveReductiveStage
import EValuesFactorization.CoveredCartanLieData
import EValuesFactorization.PrincipalBlockDirections
import WideE.PrincipalWeights
import WideE.PositiveKostantNormalizer

/-! A primitive Cartan in a reductive stage supplies the full factorial big-cell construction. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule Module WideE
open scoped Matrix TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H W K : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing K] [Algebra k K] [IsDomain K] [IsNoetherianRing K] [UniqueFactorizationMonoid K]
  [AddCommGroup W] [NoZeroSMulDivisors ℤ W] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H

set_option maxHeartbeats 3300000 in
/-- The literal torus of a reductive stage supplies its strict triangular
tangents from the principal Cartan grading. The pairing hypothesis gives
factoriality after adjoining the stage to any factorial coefficient algebra. -/
theorem uniqueFactorizationMonoid_tensor_of_primitiveCartan
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (hCompl : IsCompl S (center k g))
    (d : ι → W) (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : Surjective π)
    (hTorus : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = z.val)
    (hPrimitive : ∀ ν : b.support → diagonalCharacterLattice d →+ ℤ,
      (∀ i j, (ν i (diagonalCharacter d j) : k) =
        hopfLieMatrix U.val (S.incl (-(LieAlgebra.IsKilling.rootSystem C).coroot i.val : C)) j j) →
      ∃ χ : b.support → diagonalCharacterLattice d,
        (∀ i, ν i (χ i) = 1) ∧ ∀ i j, i ≠ j → ν j (χ i) = 0) :
    UniqueFactorizationMonoid (K ⊗[k] H) := by
  classical
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let c := finBasis k (HopfCotangent k H)
  let Q := diagonalWeightAlgebra k d
  let Θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let ΘQ := hopfLieVectorInvariantDerivations (k := k) (H := Q)
  let h := principalCartanElement b
  obtain ⟨rank, ⟨eQ⟩⟩ := diagonalWeightLattice_exists_basis d
  have hOff (i j : ι) (hij : i ≠ j) : π (U.val i j) = 0 := (hTorus i j).trans (if_neg hij)
  have hDiag (z : C) : ∃ s : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal s := by
    obtain ⟨v, hv⟩ := hLift z
    rw [← hv]
    exact hopfLieMatrix_diagonal_of_coveringTorusLift U.val π hOff v
  have hSum (D : g) : ∃ x z, z ∈ center k g ∧ D = S.incl x + z := by
    have hD : D ∈ S ⊔ center k g := hCompl.sup_eq_top ▸ LieSubmodule.mem_top D
    obtain ⟨x, hx, z, hz, hEq⟩ := (LieSubmodule.mem_sup _ _ _).mp hD
    exact ⟨⟨x, hx⟩, z, hz, hEq.symm⟩
  by_cases hAbelian : Subsingleton S
  · let w : ι → ℤ := fun _ => 0
    let xL : Empty → HopfLieVector k H k := Empty.elim
    let xR : Empty → HopfLieVector k H k := Empty.elim
    have hH : (h : S) = 0 := hAbelian.elim _ _
    have hW : hopfLieMatrix U.val (S.incl h) = Matrix.diagonal (fun i => (w i : k)) := by
      change hopfLieMatrix U.val (S.incl (h : S)) = _
      rw [hH, show S.incl (0 : S) = 0 from rfl]
      ext i j
      simp [hopfLieMatrix, w]
    have hSpan : Surjective (fun z : (HopfLieVector k Q k) × (Empty → k) × (Empty → k) =>
        (∑ r, z.2.1 r • xL r) +
          hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
          ∑ r, z.2.2 r • xR r) := by
      intro x
      obtain ⟨z, t, ht, hEq⟩ := hSum (Θ x)
      have hz : z = 0 := hAbelian.elim _ _
      rw [hz, show S.incl (0 : S) = 0 from rfl, zero_add] at hEq
      obtain ⟨D, hD⟩ := hCenter ⟨t, ht⟩
      refine ⟨(ΘQ.symm D, Empty.elim, Empty.elim), ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
      apply Θ.injective
      have hCompat := congrFun (hopfInvariantDerivationsMap_eq_cotangentPullback π) D
      exact hCompat.symm.trans (hD.trans hEq.symm)
    exact uniqueFactorizationMonoid_tensor_of_actualPrimitiveReductiveStage c U hΔ hε hGen S C b w
      hW hDiag hSum d eQ π hπ hTorus hLift xL xR (fun r => r.elim) (fun r => r.elim) hSpan hPrimitive
  letI : Nontrivial S := not_subsingleton_iff_nontrivial.mp hAbelian
  letI : Nonempty b.support := principalRootBase_nonempty_support b
  obtain ⟨_, _, _, _, _, hTriple⟩ := exists_principalSl2Triple_of_rootBase b
  have hRegular (α : C.root) : (LieAlgebra.IsKilling.rootSystem C).root α h ≠ 0 := by
    obtain ⟨n, hn, hEval⟩ := principalCartanElement_root_height b α
    change (LieAlgebra.IsKilling.rootSystem C).root α (principalCartanElement b) ≠ 0
    rw [hEval]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) hn)
  have hLiftZero (x : S) (hx : ⁅(h : S), x⁆ = 0) :
      ∃ z : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π z = (x : g) :=
    hLift ⟨x, (lie_regularCartan_eq_zero_iff_mem h hRegular x).mp hx⟩
  obtain ⟨s, hs⟩ := hDiag h
  obtain ⟨w, _, _, _, xL, xR, hw, hxL, hxR, hSpan⟩ :=
    exists_blockDirections_of_principalTriple_with_weights U hΔ S hCompl hTriple
      (isSemisimple_ad_of_mem_isCartanSubalgebra (K := k) (H := C) h.property)
      s hs π hLiftZero hCenter
  exact uniqueFactorizationMonoid_tensor_of_actualPrimitiveReductiveStage c U hΔ hε hGen S C b w
    hw hDiag hSum d eQ π hπ hTorus hLift xL xR hxL hxR hSpan hPrimitive

end

end EValuesFactorization
