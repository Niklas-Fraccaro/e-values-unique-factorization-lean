import EValuesFactorization.TensorLocalization
import EValuesFactorization.ValueFractionScalars
import EValuesFactorization.LaurentValueConjugates

/-! Fraction fields of the scalar-localized tensor charts. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

/-- The literal localization at the nonzero coefficients embeds in the
original fraction field through the localization map. -/
def scalarLocalizationFractionMap
    {B A : Type*} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] {f : B →+* A}
    (hf : Function.Injective f) : Localization (scalarDenominators f) →+* FractionRing A :=
  let M := scalarDenominators f
  let L := Localization M
  letI : Algebra L (FractionRing A) := IsLocalization.localizationAlgebraOfSubmonoidLe L (FractionRing A)
    M A⁰ (scalarDenominators_le_nonZeroDivisors hf)
  algebraMap L (FractionRing A)

theorem scalarLocalizationFractionMap_algebraMap
    {B A : Type*} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] {f : B →+* A}
    (hf : Function.Injective f) (a : A) :
    scalarLocalizationFractionMap hf (algebraMap A (Localization (scalarDenominators f)) a) =
      algebraMap A (FractionRing A) a := by
  let M := scalarDenominators f
  let L := Localization M
  let F := FractionRing A
  letI : Algebra L F := IsLocalization.localizationAlgebraOfSubmonoidLe L F M A⁰ (scalarDenominators_le_nonZeroDivisors hf)
  letI : IsScalarTower A L F := IsLocalization.localization_isScalarTower_of_submonoid_le L F
    M A⁰ (scalarDenominators_le_nonZeroDivisors hf)
  exact (IsScalarTower.algebraMap_apply A L F a).symm

theorem scalarLocalizationFractionMap_injective
    {B A : Type*} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] {f : B →+* A}
    (hf : Function.Injective f) : Function.Injective (scalarLocalizationFractionMap hf) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (scalarDenominators f) (scalarLocalizationFractionMap hf)).mpr
  intro a b
  let L := Localization (scalarDenominators f)
  change algebraMap A L a = algebraMap A L b ↔
    scalarLocalizationFractionMap hf (algebraMap A L a) = scalarLocalizationFractionMap hf (algebraMap A L b)
  rw [scalarLocalizationFractionMap_algebraMap, scalarLocalizationFractionMap_algebraMap,
    (IsLocalization.injective L (scalarDenominators_le_nonZeroDivisors hf)).eq_iff,
    (IsFractionRing.injective A (FractionRing A)).eq_iff]

/-- Laurent containment with coefficients in the scalar field is preserved
when the nonzero coefficients of the original ring are inverted. -/
theorem scalarLocalizationFractionRange_le_coordinateLaurentSubring
    {B A ι : Type*} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] {f : B →+* A}
    (hf : Function.Injective f) (x : ι → FractionRing A) :
    let K := FractionRing B
    let F := FractionRing A
    letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
    (algebraMap A F).range ≤ coordinateLaurentSubring (K := K) x →
      (scalarLocalizationFractionMap hf).range ≤ coordinateLaurentSubring (K := K) x := by
  let K := FractionRing B
  let F := FractionRing A
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  let R := coordinateLaurentSubring (K := K) x
  let M := scalarDenominators f
  let j := scalarLocalizationFractionMap hf
  change (algebraMap A F).range ≤ R → j.range ≤ R
  intro h _ hz
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M z
  obtain ⟨b, hb, hbs⟩ := s.property
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hDen : algebraMap A F (f b) ≠ 0 :=
    (map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr ((map_ne_zero_iff f hf).mpr hb₀)
  have he := congrArg j hs
  rw [map_mul, scalarLocalizationFractionMap_algebraMap, scalarLocalizationFractionMap_algebraMap, ← hbs] at he
  rw [(eq_div_iff hDen).mpr he, div_eq_mul_inv]
  apply R.mul_mem (h ⟨a, rfl⟩)
  rw [← valueFractionScalarMap_algebraMap hf b, ← map_inv₀]
  exact Subring.subset_closure (Or.inl ⟨(algebraMap B K b)⁻¹, rfl⟩)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The scalar-localized tensor chart induces an isomorphism of fraction fields
over the coefficient field. It takes the original ring through the original localization map. -/
theorem exists_scalarLocalizationFractionEquiv
    {k B C A : Type} [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    [CommRing C] [Algebra k C] [CommRing A] [IsDomain A] [Algebra B A]
    (hf : Function.Injective (algebraMap B A)) (e : B ⊗[k] C ≃ₐ[B] A) :
    let K := FractionRing B
    let F := FractionRing A
    let L := Localization (scalarDenominators (algebraMap B A))
    let T := K ⊗[k] C
    letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
    letI : Algebra K L := (scalarFieldMap (algebraMap B A)).toAlgebra
    ∃ (u : F ≃ₐ[K] FractionRing T), ∀ a : A,
      u (algebraMap A F a) = algebraMap T (FractionRing T)
        (scalarLocalizationTensorAlgEquiv e (algebraMap A L a)) := by
  let K := FractionRing B
  let F := FractionRing A
  let M := scalarDenominators (algebraMap B A)
  let L := Localization M
  let T := K ⊗[k] C
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  letI : Algebra K L := (scalarFieldMap (algebraMap B A)).toAlgebra
  have hM : M ≤ A⁰ := scalarDenominators_le_nonZeroDivisors hf
  letI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors (S := L) A hM
  letI : Algebra L F := IsLocalization.localizationAlgebraOfSubmonoidLe L F M A⁰ hM
  letI : IsScalarTower A L F := IsLocalization.localization_isScalarTower_of_submonoid_le L F M A⁰ hM
  letI : IsFractionRing L F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M L F
  letI : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun t => by
    have h : algebraMap K F = (algebraMap L F).comp (algebraMap K L) := by
      apply IsFractionRing.ringHom_ext (A := B)
      intro b
      change valueFractionScalarMap hf (algebraMap B K b) =
        algebraMap L F (scalarFieldMap (algebraMap B A) (algebraMap B K b))
      rw [valueFractionScalarMap_algebraMap, scalarFieldMap_algebraMap, ← IsScalarTower.algebraMap_apply A L F]
    exact RingHom.congr_fun h t
  let eT := scalarLocalizationTensorAlgEquiv e
  letI : IsDomain T := Function.Injective.isDomain eT.symm eT.symm.injective
  refine ⟨IsFractionRing.algEquivOfAlgEquiv eT, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply A L F]
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap eT (algebraMap A L a)

end

end EValuesFactorization
