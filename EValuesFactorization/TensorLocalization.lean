import EValuesFactorization.Localization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-! Localizing at nonzero coefficients replaces the left tensor factor by
its fraction field. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

variable {k B C E : Type*} [CommRing k] [CommRing B] [IsDomain B]
  [CommRing C] [CommRing E] [Algebra k B] [Algebra k C] [Algebra B E]

/-- The literal scalar localization as an algebra over the fraction field of the coefficients. -/
def scalarLocalizationTensorAlgEquiv (e : (B ⊗[k] C) ≃ₐ[B] E) :
    let L := Localization (scalarDenominators (algebraMap B E))
    letI : Algebra (FractionRing B) L := (scalarFieldMap (algebraMap B E)).toAlgebra
    L ≃ₐ[FractionRing B] (FractionRing B ⊗[k] C) := by
  let K := FractionRing B
  let L := Localization (scalarDenominators (algebraMap B E))
  letI : Algebra K L := (scalarFieldMap (algebraMap B E)).toAlgebra
  letI : IsScalarTower B K L := IsScalarTower.of_algebraMap_eq fun b =>
    (scalarFieldMap_algebraMap (algebraMap B E) b).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid E B⁰) L :=
    inferInstanceAs (IsLocalization (scalarDenominators (algebraMap B E)) L)
  letI : Algebra.IsPushout B K E L := (Algebra.isPushout_of_isLocalization B⁰ K E L).symm
  exact (Algebra.IsPushout.equiv B K E L).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans
      (Algebra.TensorProduct.cancelBaseChange k B K K C))

/-- The scalar localization of a ring with a tensor decomposition. -/
def scalarLocalizationTensorEquiv (e : (B ⊗[k] C) ≃ₐ[B] E) :
    Localization (scalarDenominators (algebraMap B E)) ≃+* (FractionRing B ⊗[k] C) :=
  letI : Algebra (FractionRing B) (Localization (scalarDenominators (algebraMap B E))) :=
    (scalarFieldMap (algebraMap B E)).toAlgebra
  (scalarLocalizationTensorAlgEquiv e).toRingEquiv

omit [IsDomain B] in
/-- Factoriality of the tensor product with the scalar fraction field gives the
factoriality of the actual localization. -/
theorem scalarLocalization_factorial_of_tensorDecomposition
    [IsDomain (Localization (scalarDenominators (algebraMap B E)))]
    [IsDomain (FractionRing B ⊗[k] C)] [UniqueFactorizationMonoid (FractionRing B ⊗[k] C)]
    (e : (B ⊗[k] C) ≃ₐ[B] E) :
    UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B E))) :=
  (scalarLocalizationTensorEquiv e).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

end

end EValuesFactorization
