import EValuesFactorization.TripleTensorBaseChange
import EValuesFactorization.ScalarExtendedPrincipalChart
import EValuesFactorization.ExtendedBigCellFractionUniqueness
import EValuesFactorization.ScalarExtendedHopfPointLaws

/-! The big-cell multiplication chart remains the literal multiplication chart after scalar extension. -/

noncomputable section

open WideE StrictEUnit
open scoped TensorProduct

namespace EValuesFactorization

variable {k J H A B C : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Field J] [CharZero J] [Algebra k J] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

local notation "HΩ" => (J ⊗[k] H)
local notation "AΩ" => (J ⊗[k] A)
local notation "BΩ" => (J ⊗[k] B)
local notation "CΩ" => (J ⊗[k] C)
local notation "Chart" => ((A ⊗[k] B) ⊗[k] C)
local notation "ChartΩ" => ((AΩ ⊗[J] BΩ) ⊗[J] CΩ)

set_option maxHeartbeats 850000 in
private theorem tripleHopfProduct_eq_factors {F H U D V : Type*}
    [Field F] [CommRing H] [CommRing U] [CommRing D] [CommRing V]
    [HopfAlgebra F H] [HopfAlgebra F U] [HopfAlgebra F D] [HopfAlgebra F V]
    (πL : H →ₐc[F] U) (πD : H →ₐc[F] D) (πU : H →ₐc[F] V) :
    let T := ((U ⊗[F] D) ⊗[F] V)
    let l : U →ₐ[F] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
    let m : D →ₐ[F] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
    let r : V →ₐ[F] T := Algebra.TensorProduct.includeRight
    tripleHopfProduct πL πD πU = hopfPointMul (l.comp (πL : H →ₐ[F] U))
      (hopfPointMul (m.comp (πD : H →ₐ[F] D)) (r.comp (πU : H →ₐ[F] V))) := by
  intro T l m r
  letI : Group (H →ₐ[F] T) := hopfPointGroup (k := F) (H := H) (A := T)
  let p := l.comp (πL : H →ₐ[F] U)
  let q := m.comp (πD : H →ₐ[F] D)
  let r' := r.comp (πU : H →ₐ[F] V)
  change p * (q * (r' * 1)) = p * (q * r')
  rw [mul_one]

private def scalarExtendedRestriction
    {F J H U V : Type*} [Field F] [Field J] [Algebra F J] [CommRing H]
    [Algebra F H] [CommRing U] [Algebra J U] [CommRing V] [Algebra J V]
    [Algebra F V] [IsScalarTower F J V]
    (e : U →ₐ[J] V) (f : (J ⊗[F] H) →ₐ[J] U) : H →ₐ[F] V :=
  ((e.comp f).restrictScalars F).comp Algebra.TensorProduct.includeRight

private theorem scalarExtendedPoint_restrict_postcompose_mul
    {F J H U V : Type*} [Field F] [Field J] [Algebra F J] [CommRing H]
    [HopfAlgebra F H] [CommRing U] [Algebra J U] [CommRing V] [Algebra J V]
    [Algebra F V] [IsScalarTower F J V]
    (e : U →ₐ[J] V) (p q : (J ⊗[F] H) →ₐ[J] U) :
    letI : HopfAlgebra J (J ⊗[F] H) := hopfScalarExtension J
    scalarExtendedRestriction e (hopfPointMul p q) =
      hopfPointMul (scalarExtendedRestriction e p) (scalarExtendedRestriction e q) := by
  letI : HopfAlgebra J (J ⊗[F] H) := hopfScalarExtension J
  change ((e.comp (hopfPointMul p q)).restrictScalars F).comp Algebra.TensorProduct.includeRight = _
  rw [hopfPointMul_postcompose (k := J) (H := J ⊗[F] H) (A := U) (B := V) e p q]
  exact scalarExtendedPoint_restrict_mul (k := F) (J := J) (H := H) (V := V) (e.comp p) (e.comp q)

private theorem scalarExtendedPoint_triple_compat
    {F J H U V W : Type*} [Field F] [Field J] [Algebra F J] [CommRing H]
    [HopfAlgebra F H] [CommRing U] [Algebra J U] [CommRing V] [Algebra J V]
    [Algebra F V] [IsScalarTower F J V] [CommRing W] [Algebra F W]
    (e : U →ₐ[J] V) (t : W →ₐ[F] V)
    (l m r : (J ⊗[F] H) →ₐ[J] U) (l₀ m₀ r₀ : H →ₐ[F] W)
    (hl : scalarExtendedRestriction e l = t.comp l₀)
    (hm : scalarExtendedRestriction e m = t.comp m₀)
    (hr : scalarExtendedRestriction e r = t.comp r₀) :
    letI : HopfAlgebra J (J ⊗[F] H) := hopfScalarExtension J
    scalarExtendedRestriction e (hopfPointMul l (hopfPointMul m r)) =
      t.comp (hopfPointMul l₀ (hopfPointMul m₀ r₀)) := by
  letI : HopfAlgebra J (J ⊗[F] H) := hopfScalarExtension J
  rw [scalarExtendedPoint_restrict_postcompose_mul, scalarExtendedPoint_restrict_postcompose_mul,
    hl, hm, hr, hopfPointMul_postcompose, hopfPointMul_postcompose]

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The scalar extension comparison carries the product of the three base-changed
subgroups to the scalar extension of their original product map. -/
theorem scalarExtended_tripleHopfProduct (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C) :
    letI : HopfAlgebra J HΩ := hopfScalarExtension J
    letI : HopfAlgebra J AΩ := hopfScalarExtension J
    letI : HopfAlgebra J BΩ := hopfScalarExtension J
    letI : HopfAlgebra J CΩ := hopfScalarExtension J
    (tripleTensorBaseChangeEquiv k J A B C).toAlgHom.comp
      (tripleHopfProduct (scalarExtendBialgHom (F := J) πL) (scalarExtendBialgHom (F := J) πD)
        (scalarExtendBialgHom (F := J) πU)) =
          Algebra.TensorProduct.map (AlgHom.id J J) (tripleHopfProduct πL πD πU) := by
  letI : HopfAlgebra J HΩ := hopfScalarExtension J
  letI : HopfAlgebra J AΩ := hopfScalarExtension J
  letI : HopfAlgebra J BΩ := hopfScalarExtension J
  letI : HopfAlgebra J CΩ := hopfScalarExtension J
  let e := tripleTensorBaseChangeEquiv k J A B C
  let l : A →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let m : B →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let r : C →ₐ[k] Chart := Algebra.TensorProduct.includeRight
  let lΩ : AΩ →ₐ[J] ChartΩ := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let mΩ : BΩ →ₐ[J] ChartΩ := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let rΩ : CΩ →ₐ[J] ChartΩ := Algebra.TensorProduct.includeRight
  let b : H →ₐ[k] HΩ := Algebra.TensorProduct.includeRight
  let t : Chart →ₐ[k] J ⊗[k] Chart := Algebra.TensorProduct.includeRight
  let restrictPoint :=
    scalarExtendedRestriction (F := k) (J := J) (H := H) (U := ChartΩ) (V := J ⊗[k] Chart) e.toAlgHom
  let L₁ := lΩ.comp (scalarExtendBialgHom (F := J) πL : HΩ →ₐ[J] AΩ)
  let D₁ := mΩ.comp (scalarExtendBialgHom (F := J) πD : HΩ →ₐ[J] BΩ)
  let U₁ := rΩ.comp (scalarExtendBialgHom (F := J) πU : HΩ →ₐ[J] CΩ)
  have hL : ((e.toAlgHom.comp L₁).restrictScalars k).comp b = t.comp (l.comp (πL : H →ₐ[k] A)) := by
    apply AlgHom.ext
    intro x
    change e ((((1 : J) ⊗ₜ[k] πL x) ⊗ₜ[J] (1 : BΩ)) ⊗ₜ[J] (1 : CΩ)) =
      (1 : J) ⊗ₜ[k] ((πL x ⊗ₜ[k] (1 : B)) ⊗ₜ[k] (1 : C))
    apply e.symm.injective
    rw [e.symm_apply_apply, tripleTensorBaseChangeEquiv_symm_tmul]
    rfl
  have hD : ((e.toAlgHom.comp D₁).restrictScalars k).comp b = t.comp (m.comp (πD : H →ₐ[k] B)) := by
    apply AlgHom.ext
    intro x
    change e (((1 : AΩ) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] πD x)) ⊗ₜ[J] (1 : CΩ)) =
      (1 : J) ⊗ₜ[k] (((1 : A) ⊗ₜ[k] πD x) ⊗ₜ[k] (1 : C))
    apply e.symm.injective
    rw [e.symm_apply_apply, tripleTensorBaseChangeEquiv_symm_tmul]
    rfl
  have hU : ((e.toAlgHom.comp U₁).restrictScalars k).comp b = t.comp (r.comp (πU : H →ₐ[k] C)) := by
    apply AlgHom.ext
    intro x
    change e ((1 : AΩ ⊗[J] BΩ) ⊗ₜ[J] ((1 : J) ⊗ₜ[k] πU x)) =
      (1 : J) ⊗ₜ[k] (((1 : A) ⊗ₜ[k] (1 : B)) ⊗ₜ[k] πU x)
    apply e.symm.injective
    rw [e.symm_apply_apply, tripleTensorBaseChangeEquiv_symm_tmul]
    rfl
  have hProd : tripleHopfProduct πL πD πU =
      hopfPointMul (l.comp (πL : H →ₐ[k] A)) (hopfPointMul (m.comp (πD : H →ₐ[k] B))
        (r.comp (πU : H →ₐ[k] C))) := tripleHopfProduct_eq_factors πL πD πU
  have hProdΩ : tripleHopfProduct (scalarExtendBialgHom (F := J) πL)
      (scalarExtendBialgHom (F := J) πD) (scalarExtendBialgHom (F := J) πU) =
        hopfPointMul (k := J) (H := HΩ) (L := ChartΩ) L₁
          (hopfPointMul (k := J) (H := HΩ) (L := ChartΩ) D₁ U₁) :=
    tripleHopfProduct_eq_factors (F := J) (H := HΩ) (U := AΩ) (D := BΩ) (V := CΩ)
      (scalarExtendBialgHom (F := J) πL) (scalarExtendBialgHom (F := J) πD) (scalarExtendBialgHom (F := J) πU)
  apply scalarExtendedPoint_ext (k := k) (J := J) (H := H) (V := J ⊗[k] Chart)
  · change restrictPoint (tripleHopfProduct (scalarExtendBialgHom (F := J) πL)
      (scalarExtendBialgHom (F := J) πD) (scalarExtendBialgHom (F := J) πU)) = _
    have hMap : ((Algebra.TensorProduct.map (AlgHom.id J J) (tripleHopfProduct πL πD πU)).restrictScalars k).comp b =
        t.comp (tripleHopfProduct πL πD πU) := by
      apply AlgHom.ext
      intro a
      exact Algebra.TensorProduct.map_tmul (AlgHom.id J J) (tripleHopfProduct πL πD πU) 1 a
    have hL₁ : restrictPoint L₁ = t.comp (l.comp (πL : H →ₐ[k] A)) := hL
    have hD₁ : restrictPoint D₁ = t.comp (m.comp (πD : H →ₐ[k] B)) := hD
    have hU₁ : restrictPoint U₁ = t.comp (r.comp (πU : H →ₐ[k] C)) := hU
    rw [hProdΩ, hMap, hProd]
    have hTriple := scalarExtendedPoint_triple_compat (F := k) (J := J) (H := H)
      (U := ChartΩ) (V := J ⊗[k] Chart) (W := Chart)
      e.toAlgHom t L₁ D₁ U₁ (l.comp (πL : H →ₐ[k] A)) (m.comp (πD : H →ₐ[k] B))
      (r.comp (πU : H →ₐ[k] C))
    exact hTriple hL₁ hD₁ hU₁

set_option maxHeartbeats 2200000 in
/-- The literal multiplication chart of the scalar-extended group is the
extended principal chart, with the original denominator viewed in the new field. -/
theorem exists_tripleMulChart_over_scalarExtension (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    {d : H} (chart : Localization.Away d ≃ₐ[k] Chart)
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a) :
    letI : HopfAlgebra J HΩ := hopfScalarExtension J
    letI : HopfAlgebra J AΩ := hopfScalarExtension J
    letI : HopfAlgebra J BΩ := hopfScalarExtension J
    letI : HopfAlgebra J CΩ := hopfScalarExtension J
    let b : H →ₐ[k] HΩ := Algebra.TensorProduct.includeRight
    let dΩ := b d
    ∃ c : Localization.Away dΩ ≃ₐ[J] ChartΩ,
      ∀ a : HΩ, c (algebraMap HΩ (Localization.Away dΩ) a) =
        tripleHopfProduct (scalarExtendBialgHom (F := J) πL) (scalarExtendBialgHom (F := J) πD)
          (scalarExtendBialgHom (F := J) πU) a := by
  letI : HopfAlgebra J HΩ := hopfScalarExtension J
  letI : HopfAlgebra J AΩ := hopfScalarExtension J
  letI : HopfAlgebra J BΩ := hopfScalarExtension J
  letI : HopfAlgebra J CΩ := hopfScalarExtension J
  intro b dΩ
  obtain ⟨e, he⟩ := exists_scalarExtendedPrincipalChart (J := J) d chart
  let c := tripleTensorBaseChangeEquiv k J A B C
  have h : chart.toAlgHom.comp (IsScalarTower.toAlgHom k H (Localization.Away d)) =
      tripleHopfProduct πL πD πU := AlgHom.ext hChart
  refine ⟨e.trans c.symm, fun a => ?_⟩
  apply c.injective
  change c (c.symm (e (algebraMap HΩ (Localization.Away dΩ) a))) = _
  rw [c.apply_symm_apply]
  change e (algebraMap HΩ (Localization.Away
    ((Algebra.TensorProduct.includeRight : H →ₐ[k] HΩ) d)) a) = _
  rw [he, h]
  exact (AlgHom.congr_fun (scalarExtended_tripleHopfProduct (J := J) πL πD πU) a).symm

end EValuesFactorization
