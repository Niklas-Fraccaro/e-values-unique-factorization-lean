import EValuesFactorization.GeometricGenericBigCell
import EValuesFactorization.EtaleTranslatedCover
import EValuesFactorization.MarkedBigCellCover
import EValuesFactorization.NormalizationHopfStructure

/-! The finite normal cover from a Gauss chart is a Hopf cover when the
ground-field translations lift and its torus enlargement lifts geometrically. -/

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

universe u

variable {k H B D S K Ω : Type u} {ι σ : Type*}
  [Field k] [CharZero k] [IsAlgClosed k]
  [Field K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsGalois K Ω]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D]
  [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] [Algebra H S]
  [IsScalarTower k H S] [Algebra.IsIntegral H S] [IsIntegrallyClosed S]
  [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K] [Fintype ι] [DecidableEq ι]

attribute [local instance] hopfScalarExtension

local notation "BΩ" => (Ω ⊗[k] B)
local notation "DΩ" => (Ω ⊗[k] D)

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The marked geometric generic multiplication descends to a Hopf structure
on the actual finite affine cover, preserving the original ring inclusion. -/
theorem exists_normalizedBigCellHopfCover
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (πD : H →ₐc[k] B) (hDiag : ∀ i j, i ≠ j → πD (U.val i j) = 0)
    (i : B →ₐc[k] D)
    (hTorus : ∀ p : BΩ →ₐ[Ω] Ω, ∃ p' : DΩ →ₐ[Ω] Ω,
      p'.comp (scalarExtendBialgHom (F := Ω) i : BΩ →ₐ[Ω] DΩ) = p)
    (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (n : H →ₐ[k] k)
    (hFlip : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n)
    (f : MvPolynomial σ k) (hf : f ≠ 0) :
    let j := IsScalarTower.toAlgHom k H S
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let C := H ⧸ blockUnitriangularIdeal w' U.val
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k C := hR.quotientHopf
    let L : H →ₐc[k] A := hL.quotientBialgHom
    let R : H →ₐc[k] C := hR.quotientBialgHom
    let T := ((A ⊗[k] D) ⊗[k] C)
    let H' := Localization.Away d
    letI aHH' : Algebra H H' := inferInstanceAs (Algebra H (Localization.Away d))
    letI : SMul H H' := aHH'.toSMul
    ∀ [IsDomain T] [aST : Algebra S T],
    letI : SMul S T := aST.toSMul
    [IsScalarTower k S T] → [IsLocalization.Away (j d) T] →
    ∀ [aHT : Algebra H T] [aH'T : Algebra H' T],
    letI : SMul H T := aHT.toSMul
    letI : SMul H' T := aH'T.toSMul
    [IsScalarTower H H' T] → [IsScalarTower H S T] →
    [Algebra.FormallyEtale H' T] →
    ∀ chart : H' ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C),
      (∀ a : H, chart (algebraMap H H' a) = tripleHopfProduct L πD R a) →
      (IsScalarTower.toAlgHom k S T).comp j =
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D))
          (AlgHom.id k C)).comp (tripleHopfProduct L πD R) →
      j.toRingHom.Finite → Injective j → (T ≃ₐ[k] Localization.Away f) →
      subgroupOfLiftedTranslations ((IsScalarTower.toAlgHom k S K).comp j) = ⊤ →
      let jRing := j.toRingHom
      let eRing := (enlargedBigCellIdentity (IsScalarTower.toAlgHom k S T)).toRingHom
      ∃ I : HopfAlgebra k S,
        letI : Algebra k S := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k S := I
        ∃ j' : H →ₐc[k] S, (j' : H →ₐ[k] S).toRingHom = jRing ∧
          (Bialgebra.counitAlgHom k S).toRingHom = eRing ∧
          (letI : Algebra H S := (j' : H →ₐ[k] S).toRingHom.toAlgebra; Algebra.Etale H S) := by
  intro j w' hL hR A C
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k C := hR.quotientHopf
  intro L R T H' hT algST towerKST hLoc algHT algH'T towerHH'T towerHST etaleH'T
    chart hChart hAbove hFinite hj chartPolynomial hTranslations
  letI : CommRing T := inferInstanceAs (CommRing ((A ⊗[k] D) ⊗[k] C))
  letI : CommRing H' := inferInstanceAs (CommRing (Localization.Away d))
  letI : Algebra H H' := inferInstanceAs (Algebra H (Localization.Away d))
  letI : Algebra S T := algST
  letI : Algebra H T := algHT
  letI : Algebra H' T := algH'T
  letI : SMul S T := algST.toSMul
  letI : SMul H T := algHT.toSMul
  letI : SMul H' T := algH'T.toSMul
  letI : IsScalarTower H H' T := towerHH'T
  letI : IsScalarTower H S T := towerHST
  letI : Algebra.FormallyEtale H' T := etaleH'T
  letI : IsLocalization.Away (algebraMap H S d) T :=
    show IsLocalization.Away (j d) T from hLoc
  letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
  let jK := IsScalarTower.toAlgHom k S K
  have hLift (p : H →ₐ[k] k) :
      ∃ E : S ≃ₐ[k] S, E.toAlgHom.comp j = j.comp (hopfTranslation p).toAlgHom := by
    have hp : p ∈ subgroupOfLiftedTranslations (jK.comp j) := by
      rw [hTranslations]
      exact Subgroup.mem_top _
    obtain ⟨F, hF⟩ := hp
    have h' : F.toAlgHom.comp (jK.comp j) = jK.comp (j.comp (hopfTranslation p).toAlgHom) :=
      hF.trans (AlgHom.comp_assoc _ _ _)
    obtain ⟨E, _, hE⟩ := exists_regularCoverEquiv_of_fractionEquiv (hopfTranslation p) F h'
    exact ⟨E, hE⟩
  let chart' := (IsLocalization.algEquiv (Submonoid.powers (j d)) (Localization.Away (j d)) T).restrictScalars k
  letI : Algebra.FormallyEtale H H' := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers d)
  letI : Algebra.FormallyEtale H T := Algebra.FormallyEtale.comp H H' T
  let chartH : Localization.Away (j d) ≃ₐ[H] T :=
    (IsLocalization.algEquiv (Submonoid.powers (j d)) (Localization.Away (j d)) T).restrictScalars H
  have hActualEtale : Algebra.FormallyEtale H (Localization.Away (j d)) :=
    Algebra.FormallyEtale.of_equiv chartH.symm
  have hChartEtale : letI : Algebra H S := j.toRingHom.toAlgebra
      Algebra.FormallyEtale H (Localization.Away (j d)) := by
    have h : j.toRingHom.toAlgebra = (inferInstance : Algebra H S) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    exact h.symm ▸ hActualEtale
  have hEtale := etale_of_finite_of_translatedIdentityChart j d hd hFinite hChartEtale hLift
  obtain ⟨hNorm, hSquare⟩ :=
    coverNormality_of_polynomialBigCell_and_liftedTranslations (Ω := Ω)
      j hj d hd f hf (chart'.trans chartPolynomial) hLift
  letI : IsIntegrallyClosed (S ⊗[k] S) := hSquare
  let e := enlargedBigCellIdentity (IsScalarTower.toAlgHom k S T)
  have he := enlargedBigCellIdentity_comp L πD R i j (IsScalarTower.toAlgHom k S T) hAbove
  obtain ⟨N, hN⟩ := hLift n
  obtain ⟨F, hF, hFpoint⟩ := exists_geometricGenericTranslation_of_normalBigCell
    (K := K) (Ω := Ω) w U hΔ hε πD hDiag i hTorus d hd n hFlip N e hNorm chart hChart hAbove hFinite hN he
  let step₀ := Algebra.TensorProduct.map j j
  let step₁ := Algebra.TensorProduct.map jK (AlgHom.id k S)
  let step₂ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K Ω) (AlgHom.id k S)
  have hTensor : Algebra.TensorProduct.map (((IsScalarTower.toAlgHom k K Ω).comp jK).comp j) j =
      step₂.comp (step₁.comp step₀) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [step₀, step₁, step₂, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply]
  obtain ⟨I, j', hj', he'⟩ := exists_normalizationHopfStructure_withCounit_of_geometricGenericTranslation
    (K := K) (A' := H') (S' := T) d e hd F he (by
      rw [hF]
      rw [hTensor, AlgHom.comp_assoc, AlgHom.comp_assoc]) hFpoint
  exact ⟨I, j', hj', he', hj'.symm ▸ hEtale⟩

end EValuesFactorization
