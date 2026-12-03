import EValuesFactorization.GeometricNormalPrincipalCharts
import EValuesFactorization.NormalTensorPrincipalCharts
import EValuesFactorization.PolynomialTensorPrincipalFactorial

/-! Polynomial principal charts give normality of products and of geometric scalar extensions. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

private theorem integrallyClosed_of_ringEquiv {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed A] (e : A ≃+* B) : IsIntegrallyClosed B := by
  let K := FractionRing A
  let L := FractionRing B
  let F : K ≃+* L := IsFractionRing.ringEquivOfRingEquiv e
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  have h : (algebraMap A K).comp e.symm.toRingHom = F.symm.toRingHom.comp (algebraMap B L) := by
    apply RingHom.ext
    intro a
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.symm a).symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hx.map_of_comp_eq _ _ h)
  exact ⟨e y, (IsFractionRing.ringEquivOfRingEquiv_algebraMap e y).symm.trans
    ((congrArg F hy).trans (F.apply_symm_apply x))⟩

variable {k S ι : Type*} [Field k] [IsAlgClosed k] [CommRing S] [IsDomain S] [Algebra k S]

/-- Normality after extending coefficients follows from a cover by copies
of the same polynomial principal chart. -/
theorem isIntegrallyClosed_scalarExtension_of_polynomialCharts {J : Type*}
    [CommRing J] [IsDomain J] [UniqueFactorizationMonoid J] [Algebra k J]
    (s : Set S) (hs : Ideal.span s = ⊤) (hs₀ : ∀ a ∈ s, a ≠ 0)
    (d : MvPolynomial ι k) (hd : d ≠ 0)
    (hChart : ∀ a ∈ s, Nonempty (Localization.Away a ≃ₐ[k] Localization.Away d)) :
    IsIntegrallyClosed (J ⊗[k] S) := by
  letI : IsDomain (S ⊗[k] J) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (J ⊗[k] S) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsIntegrallyClosed (S ⊗[k] J) := by
    apply isIntegrallyClosed_tensor_of_factorialGeometricCharts s hs hs₀
    intro a ha _
    obtain ⟨c⟩ := hChart a ha
    letI : IsDomain (Localization.Away d) := IsLocalization.isDomain_of_le_nonZeroDivisors
      (MvPolynomial ι k) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
    letI : IsDomain (Localization.Away d ⊗[k] J) := tensorProduct_isDomain_of_isAlgClosed
    let e := Algebra.TensorProduct.congr c (AlgEquiv.refl : J ≃ₐ[k] J)
    exact e.symm.toMulEquiv.uniqueFactorizationMonoid (uniqueFactorizationMonoid_tensor_polynomialAway d hd)
  exact integrallyClosed_of_ringEquiv (Algebra.TensorProduct.comm k S J).toRingEquiv

/-- Two copies of a cover by the same polynomial principal chart give a
normal affine product. -/
theorem isIntegrallyClosed_square_of_polynomialCharts
    (s : Set S) (hs : Ideal.span s = ⊤) (hs₀ : ∀ a ∈ s, a ≠ 0)
    (d : MvPolynomial ι k) (hd : d ≠ 0)
    (hChart : ∀ a ∈ s, Nonempty (Localization.Away a ≃ₐ[k] Localization.Away d)) :
    IsIntegrallyClosed (S ⊗[k] S) := by
  letI : IsDomain (S ⊗[k] S) := tensorProduct_isDomain_of_isAlgClosed
  apply isIntegrallyClosed_tensor_of_factorialPrincipalCharts s s hs hs hs₀ hs₀
  intro a ha b hb _
  obtain ⟨cA⟩ := hChart a ha
  obtain ⟨cB⟩ := hChart b hb
  letI : IsDomain (Localization.Away d) := IsLocalization.isDomain_of_le_nonZeroDivisors
    (MvPolynomial ι k) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  letI : IsDomain (Localization.Away d ⊗[k] Localization.Away d) := tensorProduct_isDomain_of_isAlgClosed
  letI : UniqueFactorizationMonoid (Localization.Away d) := uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers d)
  let e := Algebra.TensorProduct.congr cB cA
  exact e.symm.toMulEquiv.uniqueFactorizationMonoid (uniqueFactorizationMonoid_tensor_polynomialAway d hd)

end EValuesFactorization
