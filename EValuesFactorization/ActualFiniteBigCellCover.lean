import EValuesFactorization.ActualBigCellTranslationGeneration
import EValuesFactorization.FiniteNormalizedBigCellHopfCover
import EValuesFactorization.FiniteTorusCharacterInclusion

/-! The finite normalization of the actual reductive group's enlarged Gauss
chart carries the induced Hopf structure and its exact marked identity. -/

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

namespace EValuesFactorization

universe u

attribute [local instance] hopfScalarExtension

variable {k H W W' ι η σ : Type u}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [AddCommGroup W] [AddCommGroup W'] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "D" => AddMonoidAlgebra k W'

set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The literal coroot extensions supply the translations needed for the
finite normalized Hopf cover of the actual reductive group. -/
theorem exists_actualFiniteBigCellCover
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
      let K := FractionRing T
      let j₀ : H →ₐ[k] ((A ⊗[k] D) ⊗[k] P) := t.comp (tripleHopfProduct L πD R)
      letI aHT : Algebra H T := RingHom.toAlgebra (R := H) (S := ((A ⊗[k] D) ⊗[k] P)) j₀.toRingHom
      letI : SMul H T := aHT.toSMul
      letI : SMul k T := (inferInstance : Algebra k T).toSMul
      letI : IsScalarTower k H T := IsScalarTower.of_algebraMap_eq (R := k) (S := H) (A := T)
        fun a => (j₀.commutes a).symm
      letI aHK : Algebra H K := inferInstanceAs (Algebra H (FractionRing T))
      letI : SMul H K := aHK.toSMul
      letI : IsScalarTower H T K :=
        IsScalarTower.of_algebraMap_eq (R := H) (S := T) (A := K) fun _ => rfl
      letI : IsScalarTower k H K :=
        IsScalarTower.of_algebraMap_eq (R := k) (S := H) (A := K) fun a => by
          rw [IsScalarTower.algebraMap_apply k T K, IsScalarTower.algebraMap_apply k H T]
          rfl
      let N := integralClosure H K
      let m : N →ₐ[H] T := integralClosureToChart (A := H) (U := T) (L := K)
      let eRing := (enlargedBigCellIdentity (m.restrictScalars k)).toRingHom
      ∃ I : HopfAlgebra k N,
        letI : Algebra k N := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k N := I
        ∃ j : H →ₐc[k] N, (j : H →ₐ[k] N).toRingHom = algebraMap H N ∧
          Injective j ∧ (j : H →ₐ[k] N).toRingHom.Finite ∧
          (Bialgebra.counitAlgHom k N).toRingHom = eRing ∧
          (letI : Algebra H N := (j : H →ₐ[k] N).toRingHom.toAlgebra; Algebra.Etale H N) := by
  intro w' hL hR A P
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k P := hR.quotientHopf
  intro L R T F i t _ _ chart hChart hFactorial hPol
  obtain ⟨hi, hFin, hUnr⟩ := finite_unramified_torusCharacterInclusion (k := k) incl hincl
  letI : Algebra.FiniteType k (diagonalWeightAlgebra k d) :=
    Algebra.FiniteType.of_surjective inferInstance (πD : H →ₐ[k] diagonalWeightAlgebra k d) hπD
  have hEtale := formallyEtale_torusCharacterInclusion (k := k) incl hincl
  let ρ : F →ₐ[k] T := t.comp chart.toAlgHom
  let ρRing : F →+* T := ρ.toRingHom
  letI : Algebra F T := @RingHom.toAlgebra F T inferInstance inferInstance ρRing
  letI : Algebra (diagonalWeightAlgebra k d) D := (i : diagonalWeightAlgebra k d →ₐ[k] D).toRingHom.toAlgebra
  obtain ⟨hρFin, _⟩ := finiteAndUnramified_bigCellExtension chart
    (i : diagonalWeightAlgebra k d →ₐ[k] D) hFin hUnr
  letI : Algebra.IsIntegral F T := ⟨hρFin.to_isIntegral⟩
  have hf₀ : f ≠ 0 := by
    intro h
    exact hf (by rw [h, map_zero])
  have hAlg (a : H) : algebraMap F T (algebraMap H F a) = t (tripleHopfProduct L πD R a) :=
    congrArg t (hChart a)
  let v := IsScalarTower.toAlgHom k T (FractionRing T)
  have hInj : Injective (v.comp (t.comp (tripleHopfProduct L πD R))) := by
    have h := (IsFractionRing.injective T (FractionRing T)).comp
      ((injective_middleTensorMap (X' := A) (Y' := P)
        (i : diagonalWeightAlgebra k d →ₐ[k] D) hi).comp
        (chart.injective.comp (IsLocalization.injective F
          (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀))))
    intro a b hab
    apply h
    change v (t (chart (algebraMap H F a))) = v (t (chart (algebraMap H F b)))
    rw [hChart a, hChart b]
    exact hab
  obtain ⟨n, _, hn, hLift⟩ := liftedTranslations_eq_top_of_actualPrimitiveBigCell
    c U hΔ hε hGen S C b w hDiag hCartanDiagonal hCompl d πD hπD hTorus incl hincl ν hPair
    f hf₀ chart hChart hAlg hInj
  exact exists_finiteNormalizedBigCellHopfCover w U hΔ hε πD (fun a b h => by rw [hTorus, if_neg h])
    i hi hFin hEtale f hf n hn q hq chart hChart hFactorial hPol hLift

end EValuesFactorization
