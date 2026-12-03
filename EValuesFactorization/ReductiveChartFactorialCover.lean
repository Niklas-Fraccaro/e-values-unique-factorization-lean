import EValuesFactorization.ActualFiniteBigCellFactorial
import EValuesFactorization.PrimitiveLatticeChart

/-! Polynomial coordinates on the two Gauss charts realize the factorial cover. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

/-- An integral finite étale Hopf cover whose ring stays factorial over scalar fields. -/
def HasFactorialEtaleCover (k H : Type) [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] : Prop :=
  ∃ (B : Type) (R : CommRing B),
    letI : CommRing B := R
    ∃ (I : HopfAlgebra k B) (hDom : IsDomain B),
      letI : Algebra k B := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k B := I
      letI : IsDomain B := hDom
      Algebra.FiniteType k B ∧
      ∃ j : H →ₐc[k] B, Injective j ∧ (j : H →ₐ[k] B).toRingHom.Finite ∧
        (letI : Algebra H B := (j : H →ₐ[k] B).toRingHom.toAlgebra; Algebra.Etale H B) ∧
        ∀ (K : Type) [Field K] [Algebra k K],
          letI : IsDomain (K ⊗[k] B) := tensorProduct_isDomain_of_isAlgClosed (A := K) (C := B)
          UniqueFactorizationMonoid (K ⊗[k] B)

private theorem hasFactorialEtaleCover_of_normalization
    {k H N : Type} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommRing N] [IsDomain N] [Algebra H N]
    (hCover : FactorialFiniteEtaleNormalization k H N) : HasFactorialEtaleCover k H := by
  obtain ⟨I, j, _, hj, hFin, hEtale, hUFD⟩ := hCover
  letI : Algebra k N := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k N := I
  let j' : H →ₐ[k] N := j
  letI : Algebra H N := j'.toRingHom.toAlgebra
  letI : IsScalarTower k H N := IsScalarTower.of_algHom j'
  have hType : Algebra.FiniteType k N := Algebra.FiniteType.trans (S := H) inferInstance hFin.finiteType
  exact ⟨N, inferInstance, I, inferInstance, hType, j, hj, hFin, hEtale, hUFD⟩

private theorem factorial_of_splitTorusPolynomialChart
    {k H A P W : Type} [Field k] [CommRing H] [Algebra k H]
    [CommRing A] [Algebra k A] [CommRing P] [Algebra k P] [AddCommGroup W]
    {f : H} [IsDomain (Localization.Away f)] {l r rank : ℕ}
    (cL : A ≃ₐ[k] MvPolynomial (Fin l) k) (cR : P ≃ₐ[k] MvPolynomial (Fin r) k)
    (basis : Basis (Fin rank) ℤ W)
    (chart : Localization.Away f ≃ₐ[k] ((A ⊗[k] AddMonoidAlgebra k W) ⊗[k] P)) :
    UniqueFactorizationMonoid (Localization.Away f) := by
  obtain ⟨q, hq, ⟨hPol⟩⟩ := exists_triplePolynomialAwayChart cL cR basis
  letI : IsDomain (Localization.Away q) := away_isDomain hq
  exact (chart.trans hPol).symm.toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers q))

variable {k H W W' ι : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [AddCommGroup W] [AddCommGroup W'] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "D" => AddMonoidAlgebra k W'

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The literal Gauss chart and the primitive enlargement give a finite
étale cover whose coordinate ring is factorial after scalar extension. -/
theorem exists_finiteEtaleFactorialCover_of_primitiveChart
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : IsCompl S (center k g))
    (d : ι → W) [IsDomain (diagonalWeightAlgebra k d)]
    (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : Surjective π)
    (hTorus : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = z.val)
    {rank : ℕ} (basis : Basis (Fin rank) ℤ (diagonalCharacterLattice d))
    (incl : diagonalCharacterLattice d →+ W') (ν : b.support → W' →+ ℤ)
    (lattice : PrimitiveLatticeChart k (diagonalCharacterLattice d) W' b.support incl ν)
    (hPair : ∀ s i, (ν s (incl (diagonalCharacter d i)) : k) =
      hopfLieMatrix U.val (S.incl ((Φ C).coroot s.val : C)) i i)
    (f : H) (hf : Bialgebra.counitAlgHom k H f ≠ 0) (l r : ℕ) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let P := H ⧸ blockUnitriangularIdeal w' U.val
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k P := hR.quotientHopf
    let L : H →ₐc[k] A := hL.quotientBialgHom
    let R : H →ₐc[k] P := hR.quotientBialgHom
    ∀ (cL : A ≃ₐ[k] MvPolynomial (Fin l) k) (cR : P ≃ₐ[k] MvPolynomial (Fin r) k)
      (chart : Localization.Away f ≃ₐ[k] ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] P)),
      (∀ a : H, chart (algebraMap H (Localization.Away f) a) = tripleHopfProduct L π R a) →
      HasFactorialEtaleCover k H := by
  intro w' hL hR A P
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k P := hR.quotientHopf
  intro L R cL cR chart hChart
  let Λ := diagonalCharacterLattice d
  let Q := diagonalWeightAlgebra k d
  let T := ((A ⊗[k] D) ⊗[k] P)
  letI : Finite (W' ⧸ incl.range) := lattice.finiteIndex
  letI : Algebra.FiniteType k D := lattice.finiteType
  letI : IsDomain D := lattice.coordinateDomain
  letI : NoZeroSMulDivisors ℤ W' := lattice.torsionFree
  obtain ⟨q, hq, ⟨hPol⟩⟩ := exists_triplePolynomialAwayChart cL cR lattice.basis
  letI : IsDomain (Localization.Away q) := away_isDomain hq
  letI : IsDomain T := Equiv.isDomain hPol.toRingEquiv
  letI : UniqueFactorizationMonoid T := hPol.symm.toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers q))
  letI : IsIntegrallyClosed T := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let toAdd : Q ≃ₐ[k] AddMonoidAlgebra k Λ :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := Λ)).symm
  let eB : ((A ⊗[k] Q) ⊗[k] P) ≃ₐ[k] ((A ⊗[k] AddMonoidAlgebra k Λ) ⊗[k] P) :=
    Algebra.TensorProduct.congr (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) toAdd)
      (AlgEquiv.refl : P ≃ₐ[k] P)
  have hFactorial [IsDomain (Localization.Away f)] : UniqueFactorizationMonoid (Localization.Away f) :=
    factorial_of_splitTorusPolynomialChart cL cR basis (chart.trans eB)
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let c := Module.finBasis k (HopfCotangent k H)
  exact @hasFactorialEtaleCover_of_normalization k H _ _ _ _ _
    ‹Algebra.FiniteType k H› _ _ _
    (exists_actualFiniteBigCellFactorialCover (k := k) (H := H) (W' := W')
      c U hΔ hε hGen S C b w hDiag hCompl d π hπ hTorus hLift hCenter incl lattice.injective
      ν lattice.weight lattice.weight_self lattice.weight_other hPair f hf q hq chart hChart @hFactorial hPol)

end

end EValuesFactorization
