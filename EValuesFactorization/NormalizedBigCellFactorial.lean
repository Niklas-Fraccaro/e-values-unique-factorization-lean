import EValuesFactorization.FiniteTorusCharacterInclusion
import EValuesFactorization.NormalizationBigCellTower
import EValuesFactorization.PrimitiveNormalizedCartanStage
import EValuesFactorization.TensorChartMapProperties

/-! The literal integral closure of the enlarged big cell has the factorial covered Cartan. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H A C W W' : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing C] [HopfAlgebra k C]
  [AddCommGroup W] [AddCommGroup W'] [NoZeroSMulDivisors ℤ W'] [Fintype ι] [DecidableEq ι]
  [IsDomain (AddMonoidAlgebra k W')] [Algebra.FiniteType k (AddMonoidAlgebra k W')]

local notation "g" => hopfInvariantDerivations k H
local notation "D" => AddMonoidAlgebra k W'
local notation "T" => ((A ⊗[k] D) ⊗[k] C)

variable [IsDomain ((A ⊗[k] AddMonoidAlgebra k W') ⊗[k] C)]
  [IsIntegrallyClosed ((A ⊗[k] AddMonoidAlgebra k W') ⊗[k] C)]
  [Algebra H ((A ⊗[k] AddMonoidAlgebra k W') ⊗[k] C)]
  [IsScalarTower k H ((A ⊗[k] AddMonoidAlgebra k W') ⊗[k] C)]

set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The marked finite normalization of the primitive Cartan enlargement
is factorial over every scalar field. The algebra and localization
structures are the ones on the literal normalized chart. -/
theorem uniqueFactorizationMonoid_tensor_of_normalizedBigCell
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
    [Finite (W' ⧸ incl.range)]
    (ν : b.support → W' →+ ℤ) (χ : b.support → W')
    (hχ₁ : ∀ s, ν s (χ s) = 1) (hχ₀ : ∀ s t, s ≠ t → ν t (χ s) = 0)
    (hPair : ∀ s l, (ν s (incl (diagonalCharacter d l)) : k) =
      hopfLieMatrix U (S.incl ((LieAlgebra.IsKilling.rootSystem C₀).coroot s.val : C₀)) l l)
    (πL : H →ₐc[k] A) (πR : H →ₐc[k] C)
    (f : H) (hf : Bialgebra.counitAlgHom k H f ≠ 0)
    (chart : Localization.Away f ≃ₐ[k] ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away f) a) = tripleHopfProduct πL π πR a)
    (hBase : IsScalarTower.toAlgHom k H T =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A)
        (torusCharacterInclusion (k := k) incl : diagonalWeightAlgebra k d →ₐ[k] D))
        (AlgHom.id k C)).comp (tripleHopfProduct πL π πR)) :
    let N := integralClosure H (FractionRing T)
    let m : N →ₐ[H] T := integralClosureToChart (A := H) (U := T) (L := FractionRing T)
    let eRing := (enlargedBigCellIdentity (m.restrictScalars k)).toRingHom
    ∀ I : HopfAlgebra k N,
      letI : Algebra k N := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k N := I
      ∀ j : H →ₐc[k] N,
        (j : H →ₐ[k] N).toRingHom = algebraMap H N →
        Injective j → (j : H →ₐ[k] N).toRingHom.Finite →
        (Bialgebra.counitAlgHom k N).toRingHom = eRing →
        ∀ (K : Type u) [Field K] [Algebra k K],
          UniqueFactorizationMonoid (K ⊗[k] N) := by
  intro N m eRing I
  let i := torusCharacterInclusion (k := k) incl
  let t : ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] C) →ₐ[k] T :=
    Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A)
      (i : diagonalWeightAlgebra k d →ₐ[k] D)) (AlgHom.id k C)
  let ρ : Localization.Away f →ₐ[k] T := t.comp chart.toAlgHom
  let r : Localization.Away f →+* T := ρ.toRingHom
  letI : Algebra (Localization.Away f) T :=
    @RingHom.toAlgebra (Localization.Away f) T inferInstance inferInstance r
  letI : IsScalarTower H (Localization.Away f) T := IsScalarTower.of_algebraMap_eq fun a =>
    (AlgHom.congr_fun hBase a).trans (congrArg t (hChart a)).symm
  obtain ⟨_, hiFin, hiUnr⟩ := finite_unramified_torusCharacterInclusion (k := k) incl hincl
  obtain ⟨hρFin, hρUnr⟩ := finiteAndUnramified_bigCellExtension chart
    (i : diagonalWeightAlgebra k d →ₐ[k] D) hiFin hiUnr
  letI : Algebra.IsIntegral (Localization.Away f) T := ⟨hρFin.to_isIntegral⟩
  letI : Algebra.FormallyUnramified (Localization.Away f) T := hρUnr
  let m₀ : N →+* T := m.toRingHom
  letI : Algebra N T := @RingHom.toAlgebra N T inferInstance inferInstance m₀
  obtain ⟨hLoc, hTower, _, _, _⟩ := normalizationBigCellTower (k := k) («T» := T) f
  letI : IsLocalization.Away (algebraMap H N f) T := hLoc
  letI : IsScalarTower H N T := hTower
  letI : Algebra k N := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k N := I
  change ∀ j : H →ₐc[k] N,
    (j : H →ₐ[k] N).toRingHom = algebraMap H N →
    Injective j → (j : H →ₐ[k] N).toRingHom.Finite →
    (Bialgebra.counitAlgHom k N).toRingHom = eRing →
    ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] N)
  intro j hj hInj hFin hMark K _ _
  letI : IsScalarTower k H N := IsScalarTower.of_algebraMap_eq fun c =>
    ((j : H →ₐ[k] N).commutes c).symm.trans (DFunLike.congr_fun hj (algebraMap k H c))
  letI : IsScalarTower k N T := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k H T, IsScalarTower.algebraMap_apply k H N,
      ← IsScalarTower.algebraMap_apply H N T]
  have hFinH : (algebraMap H N).Finite := hj ▸ hFin
  letI : Algebra.FiniteType H N := by
    have hAlg : (algebraMap H N).toAlgebra = (inferInstance : Algebra H N) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    have hFT := hFinH.finiteType
    unfold RingHom.FiniteType at hFT
    exact Eq.mp (congrArg (fun I : Algebra H N => @Algebra.FiniteType H N _ _ I) hAlg) hFT
  letI : Algebra.FiniteType k N := Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  have hAbove : (IsScalarTower.toAlgHom k N T).comp (IsScalarTower.toAlgHom k H N) =
      t.comp (tripleHopfProduct πL π πR) :=
    (AlgHom.ext fun a => (IsScalarTower.algebraMap_apply H N T a).symm).trans hBase
  have hMark' : (Bialgebra.counitAlgHom k N).toRingHom =
      (enlargedBigCellIdentity (IsScalarTower.toAlgHom k N T)).toRingHom := hMark
  obtain ⟨_, _, _, _, hFactorial⟩ := primitiveNormalizedCartanStage (K := K) U hΔ hGen
    S C₀ b hCompl d π hπ hTorus hLift hCenter incl hincl ν χ hχ₁ hχ₀ hPair
    πL πR f hf chart hChart j hj hInj hMark' hAbove
  exact hFactorial

end

end EValuesFactorization
