import WideE.TensorLocalization

/-! Scalar extension preserves the exact map to a principal chart. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k H A J : Type*} [Field k] [CommRing H] [Algebra k H]
  [CommRing A] [Algebra k A] [CommRing J] [Algebra k J]

set_option maxHeartbeats 950000 in
/-- The literal left scalar extension of the principal chart has the same
denominator, regarded as an element of the scalar-extended coordinate ring. -/
theorem exists_scalarExtendedPrincipalChart (d : H) (chart : Localization.Away d ≃ₐ[k] A) :
    let b : H →ₐ[k] J ⊗[k] H := Algebra.TensorProduct.includeRight
    let j := chart.toAlgHom.comp (IsScalarTower.toAlgHom k H (Localization.Away d))
    let t : J ⊗[k] H →ₐ[J] J ⊗[k] A := Algebra.TensorProduct.map (AlgHom.id J J) j
    ∃ e : Localization.Away (b d) ≃ₐ[J] J ⊗[k] A,
      ∀ a : J ⊗[k] H, e (algebraMap (J ⊗[k] H) (Localization.Away (b d)) a) = t a := by
  intro b j t
  let D := Localization.Away d
  let R := J ⊗[k] H
  let R' := H ⊗[k] J
  let T := J ⊗[k] A
  let T' := D ⊗[k] J
  let r : H →ₐ[k] R' := Algebra.TensorProduct.includeLeft
  let a := (IsScalarTower.toAlgHom k H D)
  let f : R' →ₐ[k] T' := Algebra.TensorProduct.map a (AlgHom.id k J)
  letI : Algebra R' T' := f.toRingHom.toAlgebra
  letI : IsLocalization.Away (r d) T' := WideE.constantTensor_isLocalizationAway d
  let c : R' ≃ₐ[k] R := Algebra.TensorProduct.comm k H J
  let eT : T' ≃ₐ[k] T := (Algebra.TensorProduct.comm k D J).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : J ≃ₐ[k] J) chart)
  letI : Algebra R T' := (f.toRingHom.comp c.symm.toRingHom).toAlgebra
  have hc : c (r d) = b d := Algebra.TensorProduct.comm_tmul k d 1
  letI : IsLocalization.Away (b d) T' := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (S := T') (Submonoid.powers (r d)) c.toRingEquiv
    rw [Submonoid.map_powers] at h
    change IsLocalization.Away (c (r d)) T' at h
    exact hc ▸ h
  letI : Algebra R T := t.toRingHom.toAlgebra
  letI : IsScalarTower J R T := IsScalarTower.of_algHom t
  have hComm (x : R) : eT (algebraMap R T' x) = algebraMap R T x := by
    suffices h : eT.toAlgHom.comp (f.comp c.symm.toAlgHom) = t.restrictScalars k from AlgHom.congr_fun h x
    apply Algebra.TensorProduct.ext'
    intro x y
    change eT (f (c.symm (x ⊗ₜ[k] y))) = t (x ⊗ₜ[k] y)
    have hSwap : c.symm (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := by
      apply c.injective
      rw [c.apply_symm_apply]
      exact (Algebra.TensorProduct.comm_tmul k y x).symm
    rw [hSwap, show f (y ⊗ₜ[k] x) = a y ⊗ₜ[k] x from (Algebra.TensorProduct.map_tmul a (AlgHom.id k J) y x),
      show t (x ⊗ₜ[k] y) = x ⊗ₜ[k] j y from (Algebra.TensorProduct.map_tmul (AlgHom.id J J) j x y)]
    change (Algebra.TensorProduct.congr (AlgEquiv.refl : J ≃ₐ[k] J) chart)
      ((Algebra.TensorProduct.comm k D J) (a y ⊗ₜ[k] x)) = x ⊗ₜ[k] chart (a y)
    simp only [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply, AlgEquiv.coe_algHom]
    rfl
  let eR : T' ≃ₐ[R] T := { eT.toRingEquiv with commutes' := hComm }
  letI : IsLocalization.Away (b d) T := IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (b d)) eR
  let e := IsLocalization.algEquiv (Submonoid.powers (b d)) (Localization.Away (b d)) T
  exact ⟨e.restrictScalars J, fun x => e.commutes x⟩

end EValuesFactorization
