import EValuesFactorization.ActualFiniteBigCellCover
import EValuesFactorization.FactorialNormalizationWitness
import EValuesFactorization.NormalizedBigCellFactorial

/-! The actual finite cover constructed from the Gauss chart is a factorial stage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

universe u

attribute [local instance] hopfScalarExtension

variable {k H W W' ι η σ : Type u}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [AddCommGroup W] [AddCommGroup W'] [NoZeroSMulDivisors ℤ W']
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [IsDomain (AddMonoidAlgebra k W')]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "D" => AddMonoidAlgebra k W'

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The finite étale Hopf cover realized by the literal enlarged Gauss chart
is factorial over all scalar fields when its lifted coroot pairings are primitive. -/
theorem exists_actualFiniteBigCellFactorialCover
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : IsCompl S (center k g))
    (d : ι → W) [IsDomain (diagonalWeightAlgebra k d)]
    (πD : H →ₐc[k] diagonalWeightAlgebra k d) (hπD : Surjective πD)
    (hTorus : ∀ i j, πD (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap πD v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap πD v = z.val)
    (incl : diagonalCharacterLattice d →+ W') (hincl : Injective incl)
    [Finite (W' ⧸ incl.range)] [Algebra.FiniteType k D]
    (ν : b.support → W' →+ ℤ) (χ : b.support → W')
    (hχ₁ : ∀ i, ν i (χ i) = 1) (hχ₀ : ∀ i j, i ≠ j → ν j (χ i) = 0)
    (hPair : ∀ i l, (ν i (incl (diagonalCharacter d l)) : k) =
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) l l)
    (f : H) (hf : Bialgebra.counitAlgHom k H f ≠ 0)
    (q : MvPolynomial σ k) (hq : q ≠ 0) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let P := H ⧸ blockUnitriangularIdeal w' U.val
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k P := hR.quotientHopf
    let L : H →ₐc[k] A := hL.quotientBialgHom
    let R : H →ₐc[k] P := hR.quotientBialgHom
    let T := ((A ⊗[k] D) ⊗[k] P)
    let F := Localization.Away f
    let i := torusCharacterInclusion (k := k) incl
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A)
      (i : diagonalWeightAlgebra k d →ₐ[k] D)) (AlgHom.id k P)
    [IsDomain T] → [IsIntegrallyClosed T] →
    ∀ chart : F ≃ₐ[k] ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] P),
      (∀ a : H, chart (algebraMap H F a) = tripleHopfProduct L πD R a) →
      ([IsDomain F] → UniqueFactorizationMonoid F) → (T ≃ₐ[k] Localization.Away q) →
      let j₀ : H →ₐ[k] ((A ⊗[k] D) ⊗[k] P) := t.comp (tripleHopfProduct L πD R)
      letI aHT : Algebra H T := RingHom.toAlgebra (R := H) (S := ((A ⊗[k] D) ⊗[k] P)) j₀.toRingHom
      let N := integralClosure H (FractionRing T)
      FactorialFiniteEtaleNormalization k H N := by
  intro w' hL hR A P
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k P := hR.quotientHopf
  intro L R T F i t _ _ chart hChart hFactorial hPol
  have hCartan (z : C) : ∃ s : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal s := by
    obtain ⟨v, hv⟩ := hLift z
    rw [← hv]
    exact hopfLieMatrix_diagonal_of_coveringTorusLift U.val πD
      (fun a l h => (hTorus a l).trans (if_neg h)) v
  have hSum (X : g) : ∃ x z, z ∈ center k g ∧ X = S.incl x + z := by
    have hX : X ∈ S ⊔ center k g := hCompl.sup_eq_top ▸ LieSubmodule.mem_top X
    obtain ⟨x, hx, z, hz, hEq⟩ := (LieSubmodule.mem_sup _ _ _).mp hX
    exact ⟨⟨x, hx⟩, z, hz, hEq.symm⟩
  have hCover := exists_actualFiniteBigCellCover
    c U hΔ hε hGen S C b w hDiag hCartan hSum d πD hπD hTorus incl hincl ν hPair
    f hf q hq chart hChart hFactorial hPol
  let j₀ : H →ₐ[k] T := t.comp (tripleHopfProduct L πD R)
  let jRing : H →+* T := j₀.toRingHom
  letI aHT : Algebra H T := @RingHom.toAlgebra H T inferInstance inferInstance jRing
  letI : SMul H T := aHT.toSMul
  letI : SMul k T := (inferInstance : Algebra k T).toSMul
  letI : IsScalarTower k H T := IsScalarTower.of_algebraMap_eq (R := k) (S := H) (A := T)
    fun a => (j₀.commutes a).symm
  let N := integralClosure H (FractionRing T)
  refine factorialFiniteEtaleNormalization_of_markedCover (k := k) (H := H) (N := N) _ hCover ?_
  exact uniqueFactorizationMonoid_tensor_of_normalizedBigCell U.val hΔ hGen
    S C b hCompl d πD hπD hTorus hLift hCenter incl hincl ν χ hχ₁ hχ₀ hPair
    L R f hf chart hChart rfl

end

end EValuesFactorization
