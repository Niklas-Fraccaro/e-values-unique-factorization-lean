import EValuesFactorization.AdditiveTorusBialgebraComparison
import EValuesFactorization.ClosedBigCellHopfTorus
import EValuesFactorization.PrimitiveCartanCoverFactorial
import EValuesFactorization.UnramifiedChartDifferential

/-! The normalized enlarged Cartan chart gives a primitive factorial Hopf stage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H A C N W W' K : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing N] [HopfAlgebra k N] [IsDomain N] [Algebra.FiniteType k N]
  [CommRing A] [HopfAlgebra k A] [CommRing C] [HopfAlgebra k C]
  [CommRing K] [Algebra k K] [IsDomain K] [IsNoetherianRing K] [UniqueFactorizationMonoid K]
  [AddCommGroup W] [AddCommGroup W'] [NoZeroSMulDivisors ℤ W'] [Fintype ι] [DecidableEq ι]
  [IsDomain (AddMonoidAlgebra k W')] [Algebra.FiniteType k (AddMonoidAlgebra k W')]
  [Algebra H N] [IsScalarTower k H N]

local notation "g" => hopfInvariantDerivations k H
local notation "D" => AddMonoidAlgebra k W'
local notation "T" => ((A ⊗[k] D) ⊗[k] C)

set_option maxHeartbeats 2600000 in
/-- The marked normalized Hopf cover has the enlarged torus as a closed
subgroup and the same Lie algebra as the lower group. Once the integer
pairings in the enlarged lattice are primitive, this actual stage is
factorial over factorial coefficients. -/
theorem primitiveNormalizedCartanStage
    (U : Matrix ι ι H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C₀ : LieSubalgebra k S) [C₀.IsCartanSubalgebra] [IsTriangularizable k C₀ S]
    (b : (LieAlgebra.IsKilling.rootSystem C₀).Base) (hCompl : IsCompl S (center k g))
    (d : ι → W) (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : Surjective π)
    (hTorus : ∀ i j, π (U i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C₀, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = z.val)
    (incl : diagonalCharacterLattice d →+ W') (hincl : Injective incl)
    (q : b.support → W' →+ ℤ) (χ : b.support → W')
    (hχ₁ : ∀ s, q s (χ s) = 1) (hχ₀ : ∀ s t, s ≠ t → q t (χ s) = 0)
    (hPair : ∀ s l, (q s (incl (diagonalCharacter d l)) : k) =
      hopfLieMatrix U (S.incl ((LieAlgebra.IsKilling.rootSystem C₀).coroot s.val : C₀)) l l)
    (πL : H →ₐc[k] A) (πR : H →ₐc[k] C)
    (f : H) (hf : Bialgebra.counitAlgHom k H f ≠ 0)
    (chart : Localization.Away f ≃ₐ[k] ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away f) a) = tripleHopfProduct πL π πR a)
    [Algebra N T] [IsScalarTower k N T] [IsLocalization.Away (algebraMap H N f) T]
    [Algebra H T] [Algebra (Localization.Away f) T] [IsScalarTower H (Localization.Away f) T]
    [IsScalarTower H N T] [Algebra.FormallyUnramified (Localization.Away f) T]
    (j : H →ₐc[k] N) (hj : (j : H →ₐ[k] N).toRingHom = (IsScalarTower.toAlgHom k H N).toRingHom)
    (hInj : Injective j)
    (hMark : (Bialgebra.counitAlgHom k N).toRingHom =
      (enlargedBigCellIdentity (IsScalarTower.toAlgHom k N T)).toRingHom) :
    let i := (AddMonoidAlgebra.mapDomainBialgHom k incl).comp multiplicativeTorusToAdditiveBialgHom
    let a := IsScalarTower.toAlgHom k N T
    let j₀ := IsScalarTower.toAlgHom k H N
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A)
      (i : diagonalWeightAlgebra k d →ₐ[k] D)) (AlgHom.id k C)
    a.comp j₀ = t.comp (tripleHopfProduct πL π πR) →
      ∃ p : N →ₐc[k] MonoidAlgebra k (Multiplicative W'), Surjective p ∧
        p.comp j = (MonoidAlgebra.mapDomainBialgHom k incl.toMultiplicative).comp π ∧
        Bijective (hopfLiePullback (A := k) (j : H →ₐ[k] N) (BialgHomClass.counitAlgHom_comp j)) ∧
        UniqueFactorizationMonoid (K ⊗[k] N) := by
  intro i a j₀ t hAbove
  obtain ⟨pA, hpA, hpASquare⟩ :=
    exists_closedBigCellHopfTorus πL π πR hπ i f hf chart hChart j hj hMark hAbove
  let r : D →ₐc[k] MonoidAlgebra k (Multiplicative W') := additiveTorusToMultiplicativeBialgHom
  let p := r.comp pA
  have hp : Surjective p := additiveTorusToMultiplicativeBialgHom_surjective.comp hpA
  have hpSquare : p.comp j = (MonoidAlgebra.mapDomainBialgHom k incl.toMultiplicative).comp π := by
    change (r.comp pA).comp j = _
    rw [BialgHom.comp_assoc, hpASquare, ← BialgHom.comp_assoc]
    exact congrArg (fun e => e.comp π) (additiveTorusToMultiplicative_comp_enlargement (k := k) incl)
  letI : IsLocalization.Away (j f) T := by
    rw [show j f = algebraMap H N f from DFunLike.congr_fun hj f]
    infer_instance
  have hAlg : (j : H →ₐ[k] N).toRingHom.toAlgebra = (inferInstance : Algebra H N) :=
    Algebra.algebra_ext _ _ fun a => DFunLike.congr_fun hj a
  have hTower : letI : Algebra H N := (j : H →ₐ[k] N).toRingHom.toAlgebra; IsScalarTower H N T :=
    hAlg.symm ▸ (inferInstance : IsScalarTower H N T)
  have hLie := bijective_hopfLiePullback_of_unramifiedPrincipalChart
    (A' := Localization.Away f) (S' := T) j hInj f hf hTower
  exact ⟨p, hp, hpSquare, hLie,
    uniqueFactorizationMonoid_tensor_of_primitiveCartanCover U hΔ hGen S C₀ b hCompl d π hπ
      hTorus hLift hCenter j hLie p hp incl hincl hpSquare q χ hχ₁ hχ₀ hPair⟩

end

end EValuesFactorization
