import EValuesFactorization.RegularCoverTranslation
import EValuesFactorization.ScalarExtendedTranslation

/-! A marked regular translation on the geometric cover gives the exact generic multiplication data. -/

noncomputable section

open WideE StrictEUnit
open scoped TensorProduct

namespace EValuesFactorization

variable {k K L A S : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [CommRing A] [HopfAlgebra k A] [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
  [Algebra S K] [IsScalarTower k S K]

local notation "AΩ" => (L ⊗[k] A)
local notation "SΩ" => (L ⊗[k] S)

set_option maxHeartbeats 1600000 in
/-- A lift of the generic lower translation and the indicated deck correction
give exactly the geometric generic translation needed to descend multiplication. -/
theorem exists_geometricGenericTranslation_of_liftedPoint [IsDomain SΩ] (e : S →ₐ[k] k)
    (hNormal : IsIntegrallyClosed SΩ) :
    letI : HopfAlgebra L AΩ := hopfScalarExtension L
    let i := IsScalarTower.toAlgHom k A S
    let q := IsScalarTower.toAlgHom k K L
    let j := IsScalarTower.toAlgHom k S K
    let p₀ := q.comp j
    let eΩ := scalarExtendPoint (A := L) ((Algebra.ofId k L).comp e)
    let pΩ := scalarExtendPoint (A := L) p₀
    let iΩ : AΩ →ₐ[L] SΩ := Algebra.TensorProduct.map (AlgHom.id L L) i
    let v := IsScalarTower.toAlgHom L SΩ (FractionRing SΩ)
    letI : Algebra AΩ SΩ := iΩ.toRingHom.toAlgebra
    e.comp i = Bialgebra.counitAlgHom k A →
    Algebra.IsIntegral AΩ SΩ →
    pΩ.comp iΩ ∈ subgroupOfLiftedTranslations (v.comp iΩ) →
    (∀ x : SΩ →ₐ[L] L, x.comp iΩ = pΩ.comp iΩ →
      ∃ δ : SΩ ≃ₐ[L] SΩ, δ.toAlgHom.comp iΩ = iΩ ∧ x.comp δ.toAlgHom = pΩ) →
    ∃ F : SΩ ≃ₐ[L] SΩ,
      let u : S →ₐ[k] SΩ := Algebra.TensorProduct.includeRight
      let f := (F.toAlgHom.restrictScalars k).comp u
      f.comp i = (Algebra.TensorProduct.map (p₀.comp i) i).comp (Bialgebra.comulAlgHom k A) ∧
      (tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp e)).comp f = p₀ := by
  letI : HopfAlgebra L AΩ := hopfScalarExtension L
  intro i q j p₀ eΩ pΩ iΩ v
  letI : Algebra AΩ SΩ := iΩ.toRingHom.toAlgebra
  letI : IsScalarTower L AΩ SΩ := IsScalarTower.of_algHom iΩ
  letI : IsIntegrallyClosed SΩ := hNormal
  intro he hInt hLift hDeck
  letI : Algebra.IsIntegral AΩ SΩ := hInt
  have heΩ : eΩ.comp iΩ = Bialgebra.counitAlgHom L AΩ := by
    apply Algebra.TensorProduct.ext'
    intro x y
    change eΩ (Algebra.TensorProduct.map (AlgHom.id L L) i (x ⊗ₜ[k] y)) = baseChangeCounit L (x ⊗ₜ[k] y)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseChangeCounit_tmul]
    change (scalarExtendPoint (A := L) ((Algebra.ofId k L).comp e)) (x ⊗ₜ[k] i y) = _
    rw [scalarExtendPoint_tmul]
    exact congrArg (fun z => x * algebraMap k L z) (AlgHom.congr_fun he y)
  obtain ⟨F, hF, hE⟩ := exists_regularCoverTranslation_of_markedPoint eΩ pΩ heΩ hLift hDeck
  have hF' : F.toAlgHom.comp iΩ = iΩ.comp (hopfTranslation (pΩ.comp iΩ)).toAlgHom := hF
  refine ⟨F, ?_, ?_⟩
  · let u : S →ₐ[k] SΩ := Algebra.TensorProduct.includeRight
    let u₀ : A →ₐ[k] AΩ := Algebra.TensorProduct.includeRight
    have hIncl : u.comp i = (iΩ.restrictScalars k).comp u₀ := by
      apply AlgHom.ext
      intro a
      change (1 : L) ⊗ₜ[k] i a = (Algebra.TensorProduct.map (AlgHom.id L L) i) ((1 : L) ⊗ₜ[k] a)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hp : pΩ.comp iΩ = scalarExtendPoint (A := L) (p₀.comp i) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      change (scalarExtendPoint (A := L) p₀) (Algebra.TensorProduct.map (AlgHom.id L L) i (a ⊗ₜ[k] b)) = _
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, scalarExtendPoint_tmul, scalarExtendPoint_tmul]
      rfl
    change ((F.toAlgHom.restrictScalars k).comp u).comp i = _
    rw [AlgHom.comp_assoc, hIncl, ← AlgHom.comp_assoc]
    change (((F.toAlgHom.comp iΩ).restrictScalars k).comp u₀) = _
    rw [hF', hp]
    exact scalarExtendedTranslation_restrict (p₀.comp i) i
  · let u : S →ₐ[k] SΩ := Algebra.TensorProduct.includeRight
    let p := tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp e)
    have hp : p = eΩ.restrictScalars k := by
      apply Algebra.TensorProduct.ext'
      intro a b
      change tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp e) (a ⊗ₜ[k] b) =
        (scalarExtendPoint (A := L) ((Algebra.ofId k L).comp e)) (a ⊗ₜ[k] b)
      rw [tensorPoint_tmul, scalarExtendPoint_tmul]
      rfl
    change p.comp ((F.toAlgHom.restrictScalars k).comp u) = p₀
    rw [hp, ← AlgHom.comp_assoc]
    change ((eΩ.comp F.toAlgHom).restrictScalars k).comp u = p₀
    rw [hE]
    exact AlgHom.ext fun x => scalarExtendPoint_one_tmul p₀ x

end EValuesFactorization
