import EValuesFactorization.EtaleBigCellSplitting
import WideE.TensorLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Extending the coefficients of a principal mixed big cell. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 950000 in
/-- Scalar extension commutes with the principal localization at the image
of the same denominator. -/
def scalarExtensionAwayEquiv
    {k A Ω : Type} [CommRing k] [CommRing A] [CommRing Ω] [Algebra k A] [Algebra k Ω]
    (s : A) :
    Localization.Away (Algebra.TensorProduct.includeRight (R := k) (A := Ω) s) ≃ₐ[Ω]
      Ω ⊗[k] Localization.Away s := by
  let L := Localization.Away s
  let S := L ⊗[k] Ω
  let J := A ⊗[k] Ω
  let U := Ω ⊗[k] A
  letI : Algebra J S := (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k A L) (AlgHom.id k Ω)).toRingHom.toAlgebra
  letI : IsLocalization.Away (algebraMap A J s) S := WideE.constantTensor_isLocalizationAway s
  letI : Algebra Ω S := Algebra.TensorProduct.rightAlgebra
  let e := Algebra.TensorProduct.comm k A Ω
  letI : Algebra U S := ((algebraMap J S).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  letI : IsScalarTower Ω U S := IsScalarTower.of_algebraMap_eq fun a => by
    change (1 : L) ⊗ₜ[k] a = Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A L)
      (AlgHom.id k Ω) (e.symm (a ⊗ₜ[k] (1 : A)))
    simp [e, Algebra.TensorProduct.comm_tmul]
  let ds := Algebra.TensorProduct.includeRight (R := k) (A := Ω) s
  letI : IsLocalization.Away ds S := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (S := S)
      (Submonoid.powers (algebraMap A J s)) e.toRingEquiv
    rw [Submonoid.map_powers] at h
    exact h
  let f : Ω ⊗[k] L ≃ₐ[Ω] S :=
    { (Algebra.TensorProduct.comm k Ω L).toRingEquiv with commutes' := fun a => rfl }
  let g := IsLocalization.algEquiv (Submonoid.powers ds) (Localization.Away ds) S
  exact (g.restrictScalars Ω).trans f.symm

set_option maxHeartbeats 1300000 in
/-- The principal mixed chart extends to every field of scalars with the
same affine and Laurent dimensions. -/
theorem exists_mixedChart_scalarExtension
    {k A Ω : Type} [Field k] [Field Ω] [CommRing A] [Algebra k A] [Algebra k Ω]
    {s : A} {r n : ℕ}
    (c : Localization.Away s ≃ₐ[k] MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) :
    let ds := Algebra.TensorProduct.includeRight (R := k) (A := Ω) s
    Nonempty (Localization.Away ds ≃ₐ[Ω] MvPolynomial (Fin n) (LaurentLattice (Fin r) Ω)) := by
  let U := Ω ⊗[k] A
  let ds := Algebra.TensorProduct.includeRight (R := k) (A := Ω) s
  let σ := Fin n ⊕ Fin r
  let P := MvPolynomial σ k
  let Q := MvPolynomial σ Ω
  obtain ⟨d, _, ⟨e⟩, hd⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator
    (k := k) (α := Fin n) (ι := Fin r)
  obtain ⟨a, _, ⟨f⟩, ha⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator
    (k := Ω) (α := Fin n) (ι := Fin r)
  let ζ : Ω ⊗[k] P ≃ₐ[Ω] Q := MvPolynomial.algebraTensorAlgEquiv k Ω
  let δ := Algebra.TensorProduct.includeRight (R := k) (A := Ω) d
  have hζ : ζ δ = a := by
    change ζ ((1 : Ω) ⊗ₜ[k] d) = a
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, hd, ha]
    simp only [map_prod, MvPolynomial.map_X]
  let v := IsLocalization.algEquivOfAlgEquiv (Localization.Away δ) (Localization.Away a) ζ
    (show (Submonoid.powers δ).map ζ.toMonoidHom = Submonoid.powers a from by
      rw [Submonoid.map_powers, show ζ.toMonoidHom δ = a from hζ])
  let u := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) (c.trans e.symm)
  exact ⟨(scalarExtensionAwayEquiv (Ω := Ω) s).trans
    (u.trans ((scalarExtensionAwayEquiv (Ω := Ω) d).symm.trans (v.trans f)))⟩

end

end EValuesFactorization
