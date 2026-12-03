import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.RegularCoverTranslation
import EValuesFactorization.ScalarExtendedTranslation
import EValuesFactorization.BigCellFactorTranslations

/-! A lifted constant translation remains lifted over every coefficient field. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k J H S : Type*} [Field k] [Field J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S]

local notation "HΩ" => (J ⊗[k] H)
local notation "SΩ" => (J ⊗[k] S)

set_option maxHeartbeats 1300000 in
/-- The pullback of a constant translation commutes with scalar extension. -/
theorem scalarExtendedTranslation_eq_map (p : H →ₐ[k] k) :
    letI : HopfAlgebra J HΩ := hopfScalarExtension J
    let q := scalarExtendPoint (A := J) ((Algebra.ofId k J).comp p)
    (hopfTranslation q).toAlgHom = Algebra.TensorProduct.map (AlgHom.id J J) (hopfTranslation p).toAlgHom := by
  letI : HopfAlgebra J HΩ := hopfScalarExtension J
  intro q
  let b : H →ₐ[k] HΩ := Algebra.TensorProduct.includeRight
  let a := (Algebra.ofId k J).comp p
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    exact ((hopfTranslation q).toAlgHom.commutes x).trans
      ((Algebra.TensorProduct.map (AlgHom.id J J) (hopfTranslation p).toAlgHom).commutes x).symm
  · change ((hopfTranslation q).toAlgHom.restrictScalars k).comp b = _
    have h₁ : ((hopfTranslation q).toAlgHom.restrictScalars k).comp b =
        (Algebra.TensorProduct.map a (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H) := by
      have h := scalarExtendedTranslation_restrict a (AlgHom.id k H)
      change (((Algebra.TensorProduct.map (AlgHom.id J J) (AlgHom.id k H)).comp
        (hopfTranslation q).toAlgHom).restrictScalars k).comp b = _ at h
      simpa only [Algebra.TensorProduct.map_id, AlgHom.id_comp] using h
    have h₂ : ((Algebra.TensorProduct.map (AlgHom.id J J) (hopfTranslation p).toAlgHom).restrictScalars k).comp b =
        b.comp (hopfTranslation p).toAlgHom := by
      apply AlgHom.ext
      intro x
      exact Algebra.TensorProduct.map_tmul (AlgHom.id J J) (hopfTranslation p).toAlgHom 1 x
    rw [h₁, h₂, eval_hopfTranslation]
    have hTensor : Algebra.TensorProduct.map a (AlgHom.id k H) =
        tensorPoint ((Algebra.ofId k HΩ).comp p) b := by
      apply Algebra.TensorProduct.ext'
      intro x y
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPoint_tmul]
      change a x ⊗ₜ[k] y = ((algebraMap k J (p x)) ⊗ₜ[k] (1 : H)) * ((1 : J) ⊗ₜ[k] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    exact congrArg (fun h => h.comp (Bialgebra.comulAlgHom k H)) hTensor

set_option maxHeartbeats 1300000 in
/-- A constant translation that is regular upstairs supplies a field lift
on the geometric cover, with the same lower translation. -/
theorem scalarExtended_mem_liftedTranslations_of_regularCoverEquiv [IsAlgClosed k] [IsDomain S]
    (i : H →ₐ[k] S) (p : H →ₐ[k] k) (e : S ≃ₐ[k] S)
    (h : e.toAlgHom.comp i = i.comp (hopfTranslation p).toAlgHom) :
    letI : HopfAlgebra J HΩ := hopfScalarExtension J
    letI : IsDomain SΩ := tensorProduct_isDomain_of_isAlgClosed
    let pΩ := scalarExtendPoint (A := J) ((Algebra.ofId k J).comp p)
    let iΩ : HΩ →ₐ[J] SΩ := Algebra.TensorProduct.map (AlgHom.id J J) i
    let j := IsScalarTower.toAlgHom J SΩ (FractionRing SΩ)
    pΩ ∈ subgroupOfLiftedTranslations (j.comp iΩ) := by
  letI : HopfAlgebra J HΩ := hopfScalarExtension J
  letI : IsDomain SΩ := tensorProduct_isDomain_of_isAlgClosed
  intro pΩ iΩ j
  let eΩ := Algebra.TensorProduct.congr (AlgEquiv.refl : J ≃ₐ[J] J) e
  apply mem_liftedTranslations_of_chartEquiv iΩ pΩ eΩ
  rw [scalarExtendedTranslation_eq_map]
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [iΩ, eΩ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_algHom, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom]
  exact congrArg (fun x : S => a ⊗ₜ[k] x) (AlgHom.congr_fun h b)

end EValuesFactorization
