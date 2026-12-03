import EValuesFactorization.ActualLiteralBlockBigCell
import EValuesFactorization.CoveredCartanLieData
import EValuesFactorization.PrincipalBlockDirections
import WideE.PositiveKostantNormalizer
import WideE.PrincipalWeights

/-! The principal grading gives the Gauss chart with the negative factor first. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

variable {k H Q : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "V" => HopfLieVector k H k
local notation "VQ" => HopfLieVector k Q k

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The principal grading of the actual reductive group gives the opposite
strict block factors and their literal multiplication chart. -/
theorem exists_actualPrincipalGaussChart
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (hCompl : IsCompl S (center k g))
    (π : H →ₐc[k] Q) (hπ : Surjective π)
    (hTorus : ∀ i j, i ≠ j → π (U.val i j) = 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π v = z.val) :
    ∃ (w : ι → ℤ),
      let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
      let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
      let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
      let A := H ⧸ blockUnitriangularIdeal w U.val
      let P := H ⧸ blockUnitriangularIdeal w' U.val
      letI : HopfAlgebra k A := hL.quotientHopf
      letI : HopfAlgebra k P := hR.quotientHopf
      let L : H →ₐc[k] A := hL.quotientBialgHom
      let R : H →ₐc[k] P := hR.quotientBialgHom
      let f := blockLeadingDetProduct w' U.val
      hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)) ∧
      Bialgebra.counitAlgHom k H f = 1 ∧
      ∃ (l r : ℕ) (chart : Localization.Away f ≃ₐ[k] ((A ⊗[k] Q) ⊗[k] P)),
        Nonempty (A ≃ₐ[k] MvPolynomial (Fin l) k) ∧ Nonempty (P ≃ₐ[k] MvPolynomial (Fin r) k) ∧
        ∀ a : H, chart (algebraMap H (Localization.Away f) a) = tripleHopfProduct L π R a := by
  classical
  let Θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let ΘQ := hopfLieVectorInvariantDerivations (k := k) (H := Q)
  let h := principalCartanElement b
  have hDirections : ∃ (w : ι → ℤ) (σ τ : Type) (Fσ : Fintype σ) (Fτ : Fintype τ)
      (xL : σ → V) (xR : τ → V),
      letI : Fintype σ := Fσ
      letI : Fintype τ := Fτ
      hopfLieMatrix U.val (S.incl (h : S)) = Matrix.diagonal (fun i => (w i : k)) ∧
      (∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0) ∧
      (∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0) ∧
      Surjective (fun z : VQ × (σ → k) × (τ → k) =>
        (∑ r, z.2.1 r • xL r) +
          hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
          ∑ r, z.2.2 r • xR r) := by
    by_cases hAbelian : Subsingleton S
    · let w : ι → ℤ := fun _ => 0
      let x : Empty → V := Empty.elim
      have hH : (h : S) = 0 := hAbelian.elim _ _
      have hW : hopfLieMatrix U.val (S.incl h) = Matrix.diagonal (fun i => (w i : k)) := by
        change hopfLieMatrix U.val (S.incl (h : S)) = _
        rw [hH, show S.incl (0 : S) = 0 from rfl]
        ext i j
        simp [hopfLieMatrix, w]
      refine ⟨w, Empty, Empty, inferInstance, inferInstance, x, x, hW,
        fun r => r.elim, fun r => r.elim, ?_⟩
      intro y
      have hy : Θ y ∈ S ⊔ center k g := hCompl.sup_eq_top ▸ LieSubmodule.mem_top _
      obtain ⟨s, hs, z, hz, he⟩ := (LieSubmodule.mem_sup _ _ _).mp hy
      have hs₀ : s = 0 := congrArg Subtype.val (hAbelian.elim (⟨s, hs⟩ : S) 0)
      rw [hs₀, zero_add] at he
      obtain ⟨D, hD⟩ := hCenter ⟨z, hz⟩
      refine ⟨(ΘQ.symm D, Empty.elim, Empty.elim), ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
      apply Θ.injective
      have hCompat := congrFun (hopfInvariantDerivationsMap_eq_cotangentPullback π) D
      exact hCompat.symm.trans (hD.trans he)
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
    obtain ⟨u, hu⟩ := hLift h
    obtain ⟨s, hs⟩ := hopfLieMatrix_diagonal_of_coveringTorusLift U.val π hTorus u
    rw [hu] at hs
    obtain ⟨w, _, Ipos, Ineg, xL, xR, hw, hxL, hxR, hSpan⟩ :=
      exists_blockDirections_of_principalTriple_with_weights (k := k) (H := H) (Q := Q) U hΔ S hCompl hTriple
        (isSemisimple_ad_of_mem_isCartanSubalgebra (K := k) (H := C) h.property)
        s hs π hLiftZero hCenter
    exact ⟨w, Ipos, Ineg, inferInstance, inferInstance, xL, xR, hw, hxL, hxR, hSpan⟩
  obtain ⟨w, σ, τ, Fσ, Fτ, xL, xR, hDiag, hxL, hxR, hSpan⟩ := hDirections
  letI : Fintype σ := Fσ
  letI : Fintype τ := Fτ
  let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
  have hSpan' : Surjective (fun z : VQ × (τ → k) × (σ → k) =>
      (∑ r, z.2.1 r • xR r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xL r) := by
    intro x
    obtain ⟨⟨q, l, r⟩, h⟩ := hSpan x
    refine ⟨(q, r, l), ?_⟩
    dsimp only at h ⊢
    rw [← h]
    abel
  obtain ⟨l, r, chart, ⟨cL⟩, ⟨cR⟩, hChart⟩ :=
    exists_actualLiteralBlockBigCell (k := k) (H := H) (Q := Q) w' U hΔ hε hGen π hπ
      (fun i j h => hTorus i j fun e => h (congrArg w' e))
      xR xL hxR hxL hSpan'
  exact ⟨w, hDiag, counit_blockLeadingDetProduct w' U.val hε, l, r, chart, ⟨cL.symm⟩, ⟨cR.symm⟩, hChart⟩

end

end EValuesFactorization
