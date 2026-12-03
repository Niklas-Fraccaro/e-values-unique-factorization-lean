import EValuesFactorization.FiniteNormalizationBigCell
import EValuesFactorization.EtaleTensorChart
import EValuesFactorization.NormalizationBigCellTower
import EValuesFactorization.NormalizedBigCellHopfCover
import EValuesFactorization.TensorChartMapProperties
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The finite Hopf cover has the literal integral closure of the lower
coordinate ring as its coordinate algebra. -/

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

universe u

variable {k H B D : Type u} {ι σ : Type u}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D]
  [Fintype ι] [DecidableEq ι]

attribute [local instance] hopfScalarExtension

set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The literal finite unramified torus enlargement in the Gauss chart gives
a normalized finite Hopf cover. Its coordinate map is the canonical inclusion. -/
theorem exists_finiteNormalizedBigCellHopfCover
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (πD : H →ₐc[k] B) (hDiag : ∀ i j, i ≠ j → πD (U.val i j) = 0)
    (i : B →ₐc[k] D) (hInj : Injective i) (hFin : (i : B →ₐ[k] D).toRingHom.Finite)
    (hEtale : formallyEtaleMap (i : B →ₐ[k] D).toRingHom) [Algebra.FiniteType k D]
    (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (n : H →ₐ[k] k)
    (hFlip : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n)
    (f : MvPolynomial σ k) (hf : f ≠ 0) :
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
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D))
      (AlgHom.id k C)
    [IsDomain T] → [IsIntegrallyClosed T] →
    ∀ chart : H' ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C),
      (∀ a : H, chart (algebraMap H H' a) = tripleHopfProduct L πD R a) →
      ([IsDomain H'] → UniqueFactorizationMonoid H') → (T ≃ₐ[k] Localization.Away f) →
      let K := FractionRing T
      let jK := (IsScalarTower.toAlgHom k T K).comp (t.comp (tripleHopfProduct L πD R))
      subgroupOfLiftedTranslations jK = ⊤ →
      let j₀ := t.comp (tripleHopfProduct L πD R)
      letI aHT : Algebra H T := j₀.toRingHom.toAlgebra
      letI : SMul H T := aHT.toSMul
      letI : SMul k T := (inferInstance : Algebra k T).toSMul
      letI : IsScalarTower k H T := IsScalarTower.of_algHom j₀
      letI aHK : Algebra H K := inferInstanceAs (Algebra H (FractionRing T))
      letI : SMul H K := aHK.toSMul
      letI : IsScalarTower H T K :=
        IsScalarTower.of_algebraMap_eq (R := H) (S := T) (A := K) fun _ => rfl
      letI : IsScalarTower k H K :=
        IsScalarTower.of_algebraMap_eq (R := k) (S := H) (A := K) fun a => by
          rw [IsScalarTower.algebraMap_apply k T K, IsScalarTower.algebraMap_apply k H T]
          rfl
      let S := integralClosure H K
      let b : S →ₐ[H] T := integralClosureToChart (A := H) (U := T) (L := K)
      let eRing := (enlargedBigCellIdentity (b.restrictScalars k)).toRingHom
      ∃ I : HopfAlgebra k S,
        letI : Algebra k S := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k S := I
        ∃ j : H →ₐc[k] S, (j : H →ₐ[k] S).toRingHom = algebraMap H S ∧
          Injective j ∧ (j : H →ₐ[k] S).toRingHom.Finite ∧
          (Bialgebra.counitAlgHom k S).toRingHom = eRing ∧
          (letI : Algebra H S := (j : H →ₐ[k] S).toRingHom.toAlgebra; Algebra.Etale H S) := by
  intro w' hL hR A C
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k C := hR.quotientHopf
  intro L R T H' t _ _ chart hChart hFactorial hPol K jK hTranslations
  letI : CommRing T := inferInstanceAs (CommRing ((A ⊗[k] D) ⊗[k] C))
  let ρ := t.comp chart.toAlgHom
  let j₀ := t.comp (tripleHopfProduct L πD R)
  letI aHT : Algebra H T := j₀.toRingHom.toAlgebra
  letI : SMul H T := aHT.toSMul
  letI : SMul k T := (inferInstance : Algebra k T).toSMul
  letI : IsScalarTower k H T := IsScalarTower.of_algHom j₀
  letI aHK : Algebra H K := inferInstanceAs (Algebra H (FractionRing T))
  letI : SMul H K := aHK.toSMul
  letI : IsScalarTower H T K :=
    IsScalarTower.of_algebraMap_eq (R := H) (S := T) (A := K) fun _ => rfl
  letI : IsScalarTower k H K :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := H) (A := K) fun a => by
      rw [IsScalarTower.algebraMap_apply k T K, IsScalarTower.algebraMap_apply k H T]
      rfl
  letI aHH' : Algebra H H' := inferInstanceAs (Algebra H (Localization.Away d))
  letI : SMul H H' := aHH'.toSMul
  letI aH'T : Algebra H' T := ρ.toRingHom.toAlgebra
  letI : SMul H' T := aH'T.toSMul
  letI : IsScalarTower H H' T := IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg t (hChart a)).symm
  let S := integralClosure H K
  let b : S →ₐ[H] T := integralClosureToChart (A := H) (U := T) (L := K)
  letI aST : Algebra S T := b.toRingHom.toAlgebra
  letI : SMul S T := aST.toSMul
  letI : Algebra B D := (i : B →ₐ[k] D).toRingHom.toAlgebra
  obtain ⟨hρFin, _⟩ := finiteAndUnramified_bigCellExtension chart (i : B →ₐ[k] D) hFin
    (Algebra.FormallyEtale.iff_unramified_and_smooth.mp hEtale).1
  letI : Module.Finite H' T := hρFin
  letI : Algebra.FormallyEtale H' T := formallyEtale_bigCellExtension chart (i : B →ₐ[k] D) hEtale
  have hd₀ : d ≠ 0 := by
    intro h
    exact hd (by rw [h, map_zero])
  have hT : Injective (algebraMap H T) := by
    have h := (injective_middleTensorMap (X' := A) (Y' := C) (i : B →ₐ[k] D) hInj).comp
      (chart.injective.comp (IsLocalization.injective H'
        (powers_le_nonZeroDivisors_of_noZeroDivisors hd₀)))
    simpa only [IsScalarTower.algebraMap_eq H H' T] using h
  letI : Module.Finite H S :=
    finite_normalization_of_finiteBigCellExtension d hd hT hFactorial
  letI : Algebra.FiniteType k S := Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  obtain ⟨hLoc, _, hk, hFracTower, hFrac⟩ := normalizationBigCellTower (k := k) (T := T) d
  letI : IsLocalization.Away (algebraMap H S d) T := hLoc
  letI : IsScalarTower H S T := IsScalarTower.of_algebraMap_eq fun a => (b.commutes a).symm
  letI : IsScalarTower k S T := hk
  letI : IsScalarTower S T K := hFracTower
  letI : IsFractionRing S K := hFrac
  letI : IsScalarTower k S K := IsScalarTower.of_algebraMap_eq (R := k) (S := S) (A := K) fun a => by
    rw [IsScalarTower.algebraMap_apply k T K, IsScalarTower.algebraMap_apply k S T,
      IsScalarTower.algebraMap_apply S T K]
  letI : IsIntegrallyClosed S := (isIntegrallyClosed_iff K).mpr fun {x} hx =>
    ⟨⟨x, isIntegral_trans (R := H) x hx⟩, rfl⟩
  let Ω := AlgebraicClosure K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let j := IsScalarTower.toAlgHom k H S
  have hj : Injective j := by
    intro x y he
    apply hT
    rw [IsScalarTower.algebraMap_apply H S T, IsScalarTower.algebraMap_apply H S T]
    exact congrArg b he
  have hAbove : (IsScalarTower.toAlgHom k S T).comp j = j₀ :=
    AlgHom.ext fun a => (IsScalarTower.algebraMap_apply H S T a).symm
  have hjK : (IsScalarTower.toAlgHom k S K).comp j = jK := by
    apply AlgHom.ext
    intro a
    change algebraMap S K (j a) = algebraMap T K (j₀ a)
    rw [IsScalarTower.algebraMap_apply S T K]
    exact congrArg (algebraMap T K) (AlgHom.congr_fun hAbove a)
  have hlifts : subgroupOfLiftedTranslations ((IsScalarTower.toAlgHom k S K).comp j) = ⊤ := by
    rw [hjK, hTranslations]
  have hLiftTorus (p : (Ω ⊗[k] B) →ₐ[Ω] Ω) :
      ∃ q : (Ω ⊗[k] D) →ₐ[Ω] Ω,
        q.comp (scalarExtendBialgHom (F := Ω) i : (Ω ⊗[k] B) →ₐ[Ω] (Ω ⊗[k] D)) = p :=
    exists_scalarExtendedPointLift_of_finite_injective (i : B →ₐ[k] D) hFin hInj p
  have hFinS : (algebraMap H S).Finite := by
    rw [RingHom.Finite]
    have hModule : (algebraMap H S).toAlgebra.toModule = (inferInstance : Module H S) := by
      apply Module.ext'
      intro r s
      apply Subtype.ext
      change algebraMap H K r * (s : K) = r • (s : K)
      exact (Algebra.smul_def r (s : K)).symm
    rw [hModule]
    infer_instance
  letI : IsLocalization.Away (j d) T := by
    change IsLocalization.Away (algebraMap H S d) T
    exact hLoc
  obtain ⟨I, j', hj', he, heEtale⟩ := exists_normalizedBigCellHopfCover (S := S) (K := K) (Ω := Ω)
    (aST := aST) (aHT := aHT) (aH'T := aH'T)
    w U hΔ hε πD hDiag i hLiftTorus d hd n hFlip f hf chart hChart hAbove
    hFinS hj hPol hlifts
  letI : Algebra k S := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k S := I
  have hj'Inj : Injective j' := by
    change Injective (j' : H →ₐ[k] S).toRingHom
    rw [hj']
    exact hj
  exact ⟨I, j', hj', hj'Inj, hj' ▸ hFinS, he, heEtale⟩

end EValuesFactorization
