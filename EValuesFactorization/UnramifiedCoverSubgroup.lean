import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.UnramifiedCoveredPoints
import Mathlib.RingTheory.Bialgebra.Hom

/-! Compatible affine lifts to an unramified group cover preserve the group law. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k H S B H' S' : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing S] [HopfAlgebra k S]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing H'] [CommRing S'] [Algebra H S] [IsScalarTower k H S]
  [Algebra H H'] [Algebra S S'] [Algebra H S'] [Algebra H' S']
  [IsScalarTower H H' S'] [IsScalarTower H S S'] [Algebra.FormallyUnramified H' S']

local notation "ι₀" => (IsScalarTower.toAlgHom k H S)

set_option maxHeartbeats 1300000 in
/-- A lift of a lower Hopf quotient that preserves the identity is a Hopf
quotient map on coordinates whenever the cover is unramified at its identity. -/
theorem exists_bialgHom_of_unramifiedCoverSubgroup (d : H) [IsLocalization.Away d H']
    [IsLocalization.Away (algebraMap H S d) S'] (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (j : H →ₐc[k] S) (hj : (j : H →ₐ[k] S) = ι₀)
    (g : H →ₐc[k] B) (f : S →ₐ[k] B) (hf : f.comp ι₀ = (g : H →ₐ[k] B))
    (he : (Bialgebra.counitAlgHom k B).comp f = Bialgebra.counitAlgHom k S) :
    ∃ h : S →ₐc[k] B, (h : S →ₐ[k] B) = f := by
  let eS := Bialgebra.counitAlgHom k S
  let eB := Bialgebra.counitAlgHom k B
  let p := tensorPoint eB eB
  let tS := Bialgebra.comulAlgHom k S
  let tB := Bialgebra.comulAlgHom k B
  let m₁ := tB.comp f
  let m₂ := (Algebra.TensorProduct.map f f).comp tS
  letI : IsDomain (B ⊗[k] B) := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType B (B ⊗[k] B) := Algebra.FiniteType.baseChange (R := k) B
  letI : Algebra.FiniteType k (B ⊗[k] B) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  letI : IsNoetherianRing (B ⊗[k] B) := Algebra.FiniteType.isNoetherianRing k _
  have hε : eS.comp ι₀ = Bialgebra.counitAlgHom k H := hj ▸ BialgHomClass.counitAlgHom_comp j
  have hOne (D : Type u) [CommRing D] [HopfAlgebra k D] :
      (tensorPoint (Bialgebra.counitAlgHom k D) (Bialgebra.counitAlgHom k D)).comp
        (Bialgebra.comulAlgHom k D) = Bialgebra.counitAlgHom k D := by
    letI : Group (D →ₐ[k] k) := hopfPointGroup
    exact one_mul (1 : D →ₐ[k] k)
  have h1 : p.comp m₁ = eS := by
    change p.comp (tB.comp f) = _
    rw [← AlgHom.comp_assoc, show p.comp tB = eB from hOne B, he]
  have hTensor : p.comp (Algebra.TensorProduct.map f f) = tensorPoint eS eS := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [p, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul,
      show ∀ a, eB (f a) = eS a from AlgHom.congr_fun he]
  have h2 : p.comp m₂ = eS := by
    change p.comp ((Algebra.TensorProduct.map f f).comp tS) = _
    rw [← AlgHom.comp_assoc, hTensor]
    exact hOne S
  have hLeft : m₁.comp ι₀ = (Algebra.TensorProduct.map (g : H →ₐ[k] B) (g : H →ₐ[k] B)).comp
      (Bialgebra.comulAlgHom k H) := by
    change (tB.comp f).comp ι₀ = _
    rw [AlgHom.comp_assoc, hf]
    exact (BialgHomClass.map_comp_comulAlgHom g).symm
  have hRight : m₂.comp ι₀ = (Algebra.TensorProduct.map (g : H →ₐ[k] B) (g : H →ₐ[k] B)).comp
      (Bialgebra.comulAlgHom k H) := by
    have hJ : tS.comp ι₀ = (Algebra.TensorProduct.map ι₀ ι₀).comp (Bialgebra.comulAlgHom k H) := by
      rw [← hj]
      exact (BialgHomClass.map_comp_comulAlgHom j).symm
    have hComp : (Algebra.TensorProduct.map f f).comp (Algebra.TensorProduct.map ι₀ ι₀) =
        Algebra.TensorProduct.map (g : H →ₐ[k] B) (g : H →ₐ[k] B) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        show ∀ a, f (ι₀ a) = g a from AlgHom.congr_fun hf]
      rfl
    change ((Algebra.TensorProduct.map f f).comp tS).comp ι₀ = _
    rw [AlgHom.comp_assoc, hJ, ← AlgHom.comp_assoc, hComp]
  let m₁' : {m : S →ₐ[k] B ⊗[k] B // p.comp m = eS} := ⟨m₁, h1⟩
  let m₂' : {m : S →ₐ[k] B ⊗[k] B // p.comp m = eS} := ⟨m₂, h2⟩
  have hm : m₂' = m₁' := unramifiedCoveredPoint_injective (A' := H') (S' := S') d hd eS p hε
    (hRight.trans hLeft.symm)
  have hMul : m₂ = m₁ := congrArg Subtype.val hm
  exact ⟨BialgHom.ofAlgHom f (LinearMap.ext fun a => AlgHom.congr_fun he a)
    (LinearMap.ext fun a => AlgHom.congr_fun hMul a), rfl⟩

end EValuesFactorization
