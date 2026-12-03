import EValuesFactorization.BigCellFactorTranslations
import EValuesFactorization.BlockTorusConjugation
import EValuesFactorization.GeometricBigCellGeneration
import EValuesFactorization.OppositeBlockMembershipExtension

/-! A lifted Cartan flip and the two Borel factors give all translations of the covered chart. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H B B' ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing B] [HopfAlgebra k B] [CommRing B'] [HopfAlgebra k B'] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2200000 in
/-- Once the Cartan flip belongs to the subgroup of lifted translations,
the two unipotent factors and the lifted torus give every lower group point. -/
theorem liftedTranslations_eq_top_of_actualBigCellAndCartanFlip
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (πD : H →ₐc[k] B) (hDiag : ∀ i j, i ≠ j → πD (U.val i j) = 0)
    (i : B →ₐc[k] B') (hTorus : ∀ p : B →ₐ[k] k, ∃ p' : B' →ₐ[k] k, p'.comp (i : B →ₐ[k] B') = p)
    (n : H →ₐ[k] k)
    (hn : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n) (d : H) (hd : d ≠ 0) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let IL := blockUnitriangularIdeal w U.val
    let IR := blockUnitriangularIdeal w' U.val
    let A := H ⧸ IL
    let C := H ⧸ IR
    letI : HopfAlgebra k A := (blockUnitriangularIdeal_isHopf w U hΔ hε).quotientHopf
    letI : HopfAlgebra k C := (blockUnitriangularIdeal_isHopf w' U hΔ hε).quotientHopf
    let πL : H →ₐc[k] A := (blockUnitriangularIdeal_isHopf w U hΔ hε).quotientBialgHom
    let πU : H →ₐc[k] C := (blockUnitriangularIdeal_isHopf w' U hΔ hε).quotientBialgHom
    let T := ((A ⊗[k] B') ⊗[k] C)
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] B')) (AlgHom.id k C)
    let P := t.comp (tripleHopfProduct πL πD πU)
    let j := (IsScalarTower.toAlgHom k T (FractionRing T)).comp P
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    [IsDomain T] → ∀ chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C),
      (∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a) →
      n ∈ subgroupOfLiftedTranslations j → subgroupOfLiftedTranslations j = ⊤ := by
  intro w' IL IR A C
  letI : HopfAlgebra k A := (blockUnitriangularIdeal_isHopf w U hΔ hε).quotientHopf
  letI : HopfAlgebra k C := (blockUnitriangularIdeal_isHopf w' U hΔ hε).quotientHopf
  intro πL πU T t P j
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  intro _ chart hChart hN
  let K := FractionRing T
  let S := subgroupOfLiftedTranslations j
  have hL (p : A →ₐ[k] k) : p.comp (πL : H →ₐ[k] A) ∈ S :=
    leftFactor_mem_liftedTranslations (K := K) πL πD πU (i : B →ₐ[k] B') p
  have hU (p : C →ₐ[k] k) : p.comp (πU : H →ₐ[k] C) ∈ S :=
    subgroup_contains_oppositeBlock_of_containingCartanFlip w U hΔ hε n hn S hN hL p
  have hD (p : B →ₐ[k] k) : p.comp (πD : H →ₐ[k] B) ∈ S := by
    obtain ⟨p', hp'⟩ := hTorus p
    letI : Group (B →ₐ[k] k) := hopfPointGroup
    let f := hopfPointPrecompose (A := k) πD
    let p₀ := p.comp (πD : H →ₐ[k] B)
    have hDiag₀ (q : B →ₐ[k] k) : U.val.map (f q) = Matrix.diagonal (fun i => q (πD (U.val i i))) := by
      apply Matrix.ext
      intro a b
      change q (πD (U.val a b)) = Matrix.diagonal (fun i => q (πD (U.val i i))) a b
      by_cases h : a = b
      · rcases h with rfl
        rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h, hDiag a b h, map_zero]
    obtain ⟨α, hα⟩ := exists_blockAlgebraEquiv_of_diagonalConjugation w U hΔ hε p₀
      (fun a => p (πD (U.val a a))) (fun a => (p⁻¹ : B →ₐ[k] k) (πD (U.val a a)))
      (hDiag₀ p) (by rw [show p₀⁻¹ = f (p⁻¹) from (map_inv f p).symm]; exact hDiag₀ _)
    rw [← hp']
    apply torusFactor_mem_liftedTranslations (K := K) πL πD πU i p' α
    letI : Group (H →ₐ[k] A) := hopfPointGroup
    letI : Group (H →ₐ[k] T) := hopfPointGroup (k := k) (H := H) (A := T)
    let l : A →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
    let pA := (Algebra.ofId k A).comp p₀
    let pT := (Algebra.ofId k T).comp p₀
    have hP (q : H →ₐ[k] A) : l.comp q⁻¹ = (l.comp q)⁻¹ := by
      change l.comp (q.comp (hopfAntipodeAlgHom k H)) = (l.comp q).comp (hopfAntipodeAlgHom k H)
      exact (AlgHom.comp_assoc _ _ _).symm
    have hConst : l.comp pA = pT := AlgHom.ext fun x => l.commutes (p₀ x)
    rw [hp']
    change (l.comp (α.toAlgHom.comp (πL : H →ₐ[k] A))) * pT = pT * (l.comp (πL : H →ₐ[k] A))
    rw [show α.toAlgHom.comp (πL : H →ₐ[k] A) = pA * (πL : H →ₐ[k] A) * pA⁻¹ from hα]
    have hMul (x y : H →ₐ[k] A) : l.comp (x * y) = l.comp x * l.comp y := by
      change l.comp (hopfPointMul (k := k) (H := H) (L := A) x y) =
        hopfPointMul (k := k) (H := H) (L := T) (l.comp x) (l.comp y)
      exact hopfPointMul_postcompose (k := k) (H := H) (A := A) (B := T) l x y
    rw [hMul, hMul, hP, hConst]
    rw [mul_assoc (pT * l.comp (πL : H →ₐ[k] A)) pT⁻¹ pT, inv_mul_cancel, mul_one]
  exact subgroup_eq_top_of_geometricBigCellFactors πL πD πU hd chart hChart S hL hD hU

end EValuesFactorization
