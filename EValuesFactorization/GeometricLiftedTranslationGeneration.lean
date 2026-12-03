import EValuesFactorization.BigCellFactorTranslations
import EValuesFactorization.GeometricBigCellGeneration
import EValuesFactorization.OppositeBlockMembershipExtension
import EValuesFactorization.ScalarExtendedBlockConjugation
import EValuesFactorization.ScalarExtendedHopfPointLaws
import EValuesFactorization.TorusFactorConjugationLift

/-! A ground-field Cartan flip and the geometric torus lifts generate
all geometric translations of the covered chart. -/

noncomputable section

open Function WideE StrictEUnit
open scoped Matrix TensorProduct

namespace EValuesFactorization

variable {k J H B D ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Field J] [CharZero J] [IsAlgClosed J] [Algebra k J] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H] [CommRing B] [HopfAlgebra k B] [CommRing D]
  [HopfAlgebra k D] [Fintype ι] [DecidableEq ι]

attribute [local instance] hopfScalarExtension

local notation "HΩ" => (J ⊗[k] H)
local notation "BΩ" => (J ⊗[k] B)
local notation "DΩ" => (J ⊗[k] D)

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Once a ground-field Cartan flip has a regular lift on the normalization,
its scalar extension and the geometric torus lifts give every geometric point. -/
theorem liftedTranslations_eq_top_over_scalarExtension
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (πD : H →ₐc[k] B) (hDiag : ∀ i j, i ≠ j → πD (U.val i j) = 0)
    (i : B →ₐc[k] D)
    (hTorus : ∀ p : BΩ →ₐ[J] J, ∃ p' : DΩ →ₐ[J] J,
      p'.comp (scalarExtendBialgHom (F := J) i : BΩ →ₐ[J] DΩ) = p)
    (n : H →ₐ[k] k)
    (hFlip : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n) (d : H) (hd : d ≠ 0) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let C := H ⧸ blockUnitriangularIdeal w' U.val
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k C := hR.quotientHopf
    let L : H →ₐc[k] A := hL.quotientBialgHom
    let R : H →ₐc[k] C := hR.quotientBialgHom
    let AΩ := J ⊗[k] A
    let CΩ := J ⊗[k] C
    letI : CommRing AΩ := inferInstanceAs (CommRing (J ⊗[k] A))
    letI : CommRing CΩ := inferInstanceAs (CommRing (J ⊗[k] C))
    letI : Algebra J AΩ := inferInstanceAs (Algebra J (J ⊗[k] A))
    letI : Algebra J CΩ := inferInstanceAs (Algebra J (J ⊗[k] C))
    let LΩ := scalarExtendBialgHom (F := J) L
    let MΩ := scalarExtendBialgHom (F := J) πD
    let RΩ := scalarExtendBialgHom (F := J) R
    let iΩ := scalarExtendBialgHom (F := J) i
    let TΩ := ((AΩ ⊗[J] DΩ) ⊗[J] CΩ)
    [IsDomain ((AΩ ⊗[J] DΩ) ⊗[J] CΩ)] →
    ∀ {K : Type*} [Field K] [Algebra J K] [Algebra TΩ K] [IsScalarTower J TΩ K]
      [IsFractionRing TΩ K],
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id J AΩ) (iΩ : BΩ →ₐ[J] DΩ))
      (AlgHom.id J CΩ)
    let j := (IsScalarTower.toAlgHom J TΩ K).comp (t.comp (tripleHopfProduct LΩ MΩ RΩ))
    let nΩ := scalarExtendPoint (A := J) ((Algebra.ofId k J).comp n)
    ∀ chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C),
      (∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct L πD R a) →
      nΩ ∈ subgroupOfLiftedTranslations j → subgroupOfLiftedTranslations j = ⊤ := by
  intro w' hL hR A C
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k C := hR.quotientHopf
  intro L R AΩ CΩ
  letI : CommRing AΩ := inferInstanceAs (CommRing (J ⊗[k] A))
  letI : CommRing CΩ := inferInstanceAs (CommRing (J ⊗[k] C))
  letI : Algebra J AΩ := inferInstanceAs (Algebra J (J ⊗[k] A))
  letI : Algebra J CΩ := inferInstanceAs (Algebra J (J ⊗[k] C))
  intro LΩ MΩ RΩ iΩ TΩ
  intro _ K _ _ _ _ _ t j nΩ chart hChart hN
  letI : IsDomain HΩ := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType J HΩ := Algebra.FiniteType.baseChange (R := k) J
  let G := subgroupOfLiftedTranslations j
  letI : Group (HΩ →ₐ[J] J) := hopfPointGroup
  letI : Group (H →ₐ[k] J) := hopfPointGroup
  let res := scalarExtendedPointMulEquiv (k := k) (J := J) (H := H)
  let G₀ := G.comap res.symm.toMonoidHom
  have hRes (p : H →ₐ[k] J) : res.symm p = scalarExtendPoint (A := J) p := by
    apply res.injective
    rw [res.apply_symm_apply]
    exact AlgHom.ext fun x => (scalarExtendPoint_one_tmul p x).symm
  have hFirst (p : AΩ →ₐ[J] J) : p.comp (LΩ : HΩ →ₐ[J] AΩ) ∈ G :=
    leftFactor_mem_liftedTranslations (K := K) LΩ MΩ RΩ (iΩ : BΩ →ₐ[J] DΩ) p
  have hLeft (p : A →ₐ[k] J) : p.comp (L : H →ₐ[k] A) ∈ G₀ := by
    change res.symm (p.comp (L : H →ₐ[k] A)) ∈ G
    rw [hRes, scalarExtendPoint_comp_bialgHom]
    exact hFirst _
  have hn : (Algebra.ofId k J).comp n ∈ G₀ := by
    change res.symm ((Algebra.ofId k J).comp n) ∈ G
    rw [hRes]
    exact hN
  have hRight (p : C →ₐ[k] J) : p.comp (R : H →ₐ[k] C) ∈ G₀ :=
    subgroup_contains_oppositeBlock_of_containingCartanFlip w U hΔ hε n hFlip G₀ hn hLeft p
  have hMiddle (p : BΩ →ₐ[J] J) : p.comp (MΩ : HΩ →ₐ[J] BΩ) ∈ G := by
    obtain ⟨p', hp'⟩ := hTorus p
    let r : H →ₐ[k] HΩ := Algebra.TensorProduct.includeRight
    let V := U.map r.toRingHom.mapMatrix.toMonoidHom
    letI : Group (BΩ →ₐ[J] J) := hopfPointGroup
    let φ := hopfPointPrecompose (A := J) MΩ
    let p₀ := p.comp (MΩ : HΩ →ₐ[J] BΩ)
    have hDiagΩ (q : BΩ →ₐ[J] J) :
        V.val.map (φ q) = Matrix.diagonal (fun l => q ((1 : J) ⊗ₜ[k] πD (U.val l l))) := by
      apply Matrix.ext
      intro a b
      change q ((1 : J) ⊗ₜ[k] πD (U.val a b)) = Matrix.diagonal
        (fun l => q ((1 : J) ⊗ₜ[k] πD (U.val l l))) a b
      by_cases h : a = b
      · rcases h with rfl
        rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h, hDiag a b h, TensorProduct.tmul_zero, map_zero]
    obtain ⟨α, hα⟩ := exists_scalarExtendedBlockAlgEquiv_of_diagonalConjugation w U hΔ hε p₀
      (fun l => p ((1 : J) ⊗ₜ[k] πD (U.val l l)))
      (fun l => (p⁻¹ : BΩ →ₐ[J] J) ((1 : J) ⊗ₜ[k] πD (U.val l l)))
      (hDiagΩ p) (by rw [show p₀⁻¹ = φ (p⁻¹) from (map_inv φ p).symm]; exact hDiagΩ _)
    rw [← hp']
    apply torusFactor_mem_liftedTranslations_of_factorConjugation (K := K)
      (k := J) (H := HΩ) (A := AΩ) (B := BΩ) (D := DΩ) (C := CΩ) LΩ MΩ RΩ iΩ p' α
    rw [hp']
    exact hα
  have hD (p : B →ₐ[k] J) : p.comp (πD : H →ₐ[k] B) ∈ G₀ := by
    change res.symm (p.comp (πD : H →ₐ[k] B)) ∈ G
    rw [hRes, scalarExtendPoint_comp_bialgHom]
    exact hMiddle _
  have hTop := subgroup_eq_top_of_geometricBigCellFactors L πD R hd chart hChart G₀ hLeft hD hRight
  apply top_unique
  intro p _
  have hp : res p ∈ G₀ := hTop.symm ▸ Subgroup.mem_top _
  change res.symm (res p) ∈ G at hp
  simpa only [res.symm_apply_apply] using hp

end EValuesFactorization
