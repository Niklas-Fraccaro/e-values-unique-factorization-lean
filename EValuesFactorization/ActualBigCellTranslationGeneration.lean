import EValuesFactorization.ActualCartanFlipFromSimpleCurves
import EValuesFactorization.ActualSimpleRootGaussUpdate
import EValuesFactorization.BigCellTranslationGeneration
import EValuesFactorization.FiniteLatticePoints
import EValuesFactorization.PointwiseGaussFractionTranslation
import EValuesFactorization.MultiplicativeTorusCoordinates

/-! Every point of the original group translates the function field of the
enlarged Gauss chart. -/

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

namespace EValuesFactorization

universe u

variable {k H W : Type u} {W' ι η : Type*}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [AddCommGroup W] [AddCommGroup W'] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "D" => AddMonoidAlgebra k W'

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The literal coroot lifts and actual simple root curves make the lifted
translation subgroup the whole lower group. -/
theorem liftedTranslations_eq_top_of_actualPrimitiveBigCell
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ X : g, ∃ x z, z ∈ center k g ∧ X = S.incl x + z)
    (d : ι → W) [IsDomain (diagonalWeightAlgebra k d)]
    (πD : H →ₐc[k] diagonalWeightAlgebra k d) (hπD : Surjective πD)
    (hTorus : ∀ i j, πD (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (incl : diagonalCharacterLattice d →+ W') (hincl : Injective incl)
    [Finite (W' ⧸ incl.range)] [Algebra.FiniteType k D]
    (ν : b.support → W' →+ ℤ)
    (hPair : ∀ i l, (ν i (incl (diagonalCharacter d l)) : k) =
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) l l)
    (f : H) (hf : f ≠ 0) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let P := H ⧸ blockUnitriangularIdeal w' U.val
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k P := hR.quotientHopf
    let πL : H →ₐc[k] A := hL.quotientBialgHom
    let πR : H →ₐc[k] P := hR.quotientBialgHom
    let j : diagonalWeightAlgebra k d →ₐc[k] D :=
      (AddMonoidAlgebra.mapDomainBialgHom k incl).comp multiplicativeTorusToAdditiveBialgHom
    let T := ((A ⊗[k] D) ⊗[k] P)
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A)
      (j : diagonalWeightAlgebra k d →ₐ[k] D)) (AlgHom.id k P)
    [IsDomain T] → [Algebra (Localization.Away f) T] → [Algebra.IsIntegral (Localization.Away f) T] →
    ∀ chart : Localization.Away f ≃ₐ[k] ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] P),
      (∀ a : H, chart (algebraMap H (Localization.Away f) a) = tripleHopfProduct πL πD πR a) →
      (∀ a : H, algebraMap (Localization.Away f) T (algebraMap H (Localization.Away f) a) =
        t (tripleHopfProduct πL πD πR a)) →
      let j₀ := (IsScalarTower.toAlgHom k T (FractionRing T)).comp (t.comp (tripleHopfProduct πL πD πR))
      letI : Group (H →ₐ[k] k) := hopfPointGroup
      Injective j₀ →
      ∃ n : H →ₐ[k] k, n ∈ subgroupOfLiftedTranslations j₀ ∧
        U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
          -Matrix.diagonal (fun i => (w i : k)) * U.val.map n ∧
        subgroupOfLiftedTranslations j₀ = ⊤ := by
  intro w' hL hR A P
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k P := hR.quotientHopf
  intro πL πR j T t
  intro _ _ _ chart hChart hAlg j₀
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  intro hInj
  let K := FractionRing T
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let G := subgroupOfLiftedTranslations j₀
  have hIncl (a : diagonalCharacterLattice d) :
      j (MonoidAlgebra.of k _ (Multiplicative.ofAdd a)) = AddMonoidAlgebra.single (incl a) 1 := by
    change AddMonoidAlgebra.mapDomain incl
      (multiplicativeTorusToAdditiveBialgHom (MonoidAlgebra.single (Multiplicative.ofAdd a) 1)) = _
    rw [multiplicativeTorusToAdditiveBialgHom_single, AddMonoidAlgebra.mapDomain_single]
  have hData (i : b.support) :=
    exists_actualSimpleRootGaussUpdate (J := K) c U hΔ hε hGen S C b w hDiag hCartanDiagonal hCompl
      d πD hπD hTorus incl j hIncl i (ν i) (hPair i)
  choose ξ γ hγ using hData
  have hG (i : b.support) (a : k) :
      ((Polynomial.aeval a).comp (γ i)).comp (πR : H →ₐ[k] P) ∈ G := by
    obtain ⟨hξ, _, hAdd, hZero, hUpdate⟩ := hγ i
    have h := rootPolynomial_le_liftedTranslations_of_gaussUpdate (K := K) f πL πD πR
      (j : diagonalWeightAlgebra k d →ₐ[k] D) chart hChart (ξ i) hξ (ν i) (γ i) hAdd hZero hUpdate
      hAlg hInj
    exact h ⟨a, rfl⟩
  have hLeft (p : A →ₐ[k] k) : p.comp (πL : H →ₐ[k] A) ∈ G :=
    leftFactor_mem_liftedTranslations (K := K) πL πD πR (j : diagonalWeightAlgebra k d →ₐ[k] D) p
  choose e he using fun i : b.support => (hγ i).2.1
  obtain ⟨n, hn, hFlip⟩ :=
    exists_actualCartanFlip_mem_of_strictBlockAndSimpleCurves c U hΔ hε hGen S C b w hDiag hCartanDiagonal
      e (fun i => (he i).1) (fun i => (he i).2.1)
      (fun i => (γ i).comp (πR : H →ₐ[k] P))
      (fun i a => by simpa only [← AlgHom.comp_assoc] using (he i).2.2 a)
      G hLeft (fun i a => by simpa only [← AlgHom.comp_assoc] using hG i a)
  refine ⟨n, hn, hFlip, ?_⟩
  refine liftedTranslations_eq_top_of_actualBigCellAndCartanFlip w U hΔ hε πD ?_ j ?_ n hFlip f hf chart hChart hn
  · intro i l hne
    rw [hTorus, if_neg hne]
  · intro p
    let e := AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := diagonalCharacterLattice d)
    obtain ⟨q, hq⟩ := exists_torusPointLift_of_finiteLatticeQuotient (k := k) incl hincl (p.comp e.toAlgHom)
    refine ⟨q, ?_⟩
    change q.comp ((AddMonoidAlgebra.mapDomainAlgHom k k incl).comp e.symm.toAlgHom) = p
    rw [← AlgHom.comp_assoc, hq, AlgHom.comp_assoc]
    exact AlgHom.ext fun a => congrArg p (e.apply_symm_apply a)

end EValuesFactorization
