import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.NormalPrincipalOpenCover
import WideE.TensorLocalization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Factoriality of the geometric principal charts implies normality after extending coefficients. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k A J : Type*} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
  [CommRing J] [IsDomain J] [Algebra k J]

set_option maxHeartbeats 1000000 in
/-- A covering family stays a cover after extending the coefficient
algebra. Factoriality on the extended charts gives normality of that extension. -/
theorem isIntegrallyClosed_tensor_of_factorialGeometricCharts (s : Set A) (hs : Ideal.span s = ⊤)
    (hs₀ : ∀ a ∈ s, a ≠ 0)
    (hChart : ∀ a ∈ s, [IsDomain (Localization.Away a ⊗[k] J)] →
      UniqueFactorizationMonoid (Localization.Away a ⊗[k] J)) : IsIntegrallyClosed (A ⊗[k] J) := by
  let R := A ⊗[k] J
  letI : IsDomain R := tensorProduct_isDomain_of_isAlgClosed
  let i : A →ₐ[k] R := Algebra.TensorProduct.includeLeft
  have hCover : Ideal.span (i '' s) = ⊤ := by
    simpa only [Ideal.map_span, Ideal.map_top] using congrArg (Ideal.map i.toRingHom) hs
  apply isIntegrallyClosed_of_normal_principalOpens (i '' s) hCover
  rintro _ ⟨a, ha, rfl⟩
  let A' := Localization.Away a
  let T := A' ⊗[k] J
  letI : IsDomain A' := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (powers_le_nonZeroDivisors_of_noZeroDivisors (hs₀ a ha))
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  let t := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A') (AlgHom.id k J)
  letI : Algebra R T := t.toRingHom.toAlgebra
  letI : IsLocalization.Away (i a) T := WideE.constantTensor_isLocalizationAway a
  let e := IsLocalization.algEquiv (Submonoid.powers (i a)) T (Localization.Away (i a))
  letI : IsDomain (Localization.Away (i a)) := MulEquiv.isDomain _ e.symm.toMulEquiv
  letI : UniqueFactorizationMonoid (Localization.Away (i a)) :=
    e.toMulEquiv.uniqueFactorizationMonoid (hChart a ha)
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end EValuesFactorization
