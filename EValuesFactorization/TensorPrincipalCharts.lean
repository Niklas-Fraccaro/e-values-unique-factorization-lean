import WideE.TensorLocalization

/-! Products of principal charts are the principal charts of the tensor product. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

open WideE

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- In the tensor product, inverting the product of the two principal
coordinates is equivalent to inverting them in the two factors. -/
theorem exists_tensorPrincipalChart (a : A) (b : B) :
    Nonempty (Localization.Away (a ⊗ₜ[k] b) ≃+*
      Localization.Away b ⊗[k] Localization.Away a) := by
  let R := A ⊗[k] B
  let Aₐ := Localization.Away a
  let Bᵦ := Localization.Away b
  let S := Aₐ ⊗[k] B
  let S' := B ⊗[k] Aₐ
  let T := Bᵦ ⊗[k] Aₐ
  letI : Algebra R S := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Aₐ)
    (AlgHom.id k B)).toRingHom.toAlgebra
  letI : IsLocalization.Away (a ⊗ₜ[k] (1 : B)) S := constantTensor_isLocalizationAway a
  letI : Algebra S' T := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k B Bᵦ)
    (AlgHom.id k Aₐ)).toRingHom.toAlgebra
  letI : IsLocalization.Away (b ⊗ₜ[k] (1 : Aₐ)) T := constantTensor_isLocalizationAway b
  let e : S' ≃ₐ[k] S := Algebra.TensorProduct.comm k B Aₐ
  letI : Algebra S T := ((algebraMap S' T).comp e.symm.toRingHom).toAlgebra
  letI : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsLocalization.Away (algebraMap R S ((1 : A) ⊗ₜ[k] b)) T := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (S := T)
      (Submonoid.powers (b ⊗ₜ[k] (1 : Aₐ))) e.toRingEquiv
    rw [Submonoid.map_powers] at h
    have hE : e.toRingEquiv (b ⊗ₜ[k] (1 : Aₐ)) = (1 : Aₐ) ⊗ₜ[k] b := by
      change (Algebra.TensorProduct.comm k B Aₐ) (b ⊗ₜ[k] (1 : Aₐ)) = _
      rw [Algebra.TensorProduct.comm_tmul]
    have hMap : algebraMap R S ((1 : A) ⊗ₜ[k] b) = (1 : Aₐ) ⊗ₜ[k] b := by
      change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Aₐ) (AlgHom.id k B))
        ((1 : A) ⊗ₜ[k] b) = _
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    rw [hE] at h
    change IsLocalization (Submonoid.powers (algebraMap R S ((1 : A) ⊗ₜ[k] b))) T
    rw [hMap]
    exact h
  letI : IsLocalization.Away (a ⊗ₜ[k] b) T := by
    have h := IsLocalization.Away.mul' S T (a ⊗ₜ[k] (1 : B)) ((1 : A) ⊗ₜ[k] b)
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers (a ⊗ₜ[k] b))
    (Localization.Away (a ⊗ₜ[k] b)) T).toRingEquiv⟩

end EValuesFactorization
