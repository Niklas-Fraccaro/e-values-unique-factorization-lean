import EValuesFactorization.TensorPrincipalCharts
import EValuesFactorization.NormalPrincipalOpenCover
import EValuesFactorization.GeometricIntegrality
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Products of factorial principal charts give normality of the affine product. -/

noncomputable section

open scoped TensorProduct Pointwise

namespace EValuesFactorization

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B]
  [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B]
  [IsDomain (A ⊗[k] B)]

/-- In a product of integral affine schemes, factorial product charts
covering both factors suffice for normality of the product. -/
theorem isIntegrallyClosed_tensor_of_factorialPrincipalCharts (s : Set A) (t : Set B)
    (hs : Ideal.span s = ⊤) (ht : Ideal.span t = ⊤)
    (hs₀ : ∀ a ∈ s, a ≠ 0) (ht₀ : ∀ b ∈ t, b ≠ 0)
    (hChart : ∀ a ∈ s, ∀ b ∈ t, [IsDomain (Localization.Away b ⊗[k] Localization.Away a)] →
      UniqueFactorizationMonoid (Localization.Away b ⊗[k] Localization.Away a)) :
    IsIntegrallyClosed (A ⊗[k] B) := by
  let R := A ⊗[k] B
  let l : A →ₐ[k] R := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[k] R := Algebra.TensorProduct.includeRight
  have hl : Ideal.span (l '' s) = ⊤ := by
    simpa only [Ideal.map_span, Ideal.map_top] using congrArg (Ideal.map l.toRingHom) hs
  have hr : Ideal.span (r '' t) = ⊤ := by
    simpa only [Ideal.map_span, Ideal.map_top] using congrArg (Ideal.map r.toRingHom) ht
  apply isIntegrallyClosed_of_normal_principalOpens ((l '' s) * (r '' t))
  · simp only [← Ideal.span_mul_span', hl, hr, Ideal.top_mul]
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have hProd : l a * r b = a ⊗ₜ[k] b := by
      change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change IsIntegrallyClosed (Localization.Away (l a * r b))
    rw [hProd]
    have hL : Function.Injective l :=
      Algebra.TensorProduct.includeLeft_injective (algebraMap k B).injective
    have hR : Function.Injective r :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective
    have hne : a ⊗ₜ[k] b ≠ 0 := hProd ▸ mul_ne_zero
      (by simpa only [map_zero] using hL.ne (hs₀ a ha))
      (by simpa only [map_zero] using hR.ne (ht₀ b hb))
    have hPowers : Submonoid.powers (a ⊗ₜ[k] b) ≤ nonZeroDivisors R := by
      rintro x ⟨n, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hne)
    letI : IsDomain (Localization.Away (a ⊗ₜ[k] b)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors R hPowers
    obtain ⟨e⟩ := exists_tensorPrincipalChart (k := k) a b
    letI : IsDomain (Localization.Away b ⊗[k] Localization.Away a) :=
      MulEquiv.isDomain _ e.symm.toMulEquiv
    letI : UniqueFactorizationMonoid (Localization.Away (a ⊗ₜ[k] b)) :=
      MulEquiv.uniqueFactorizationMonoid
        (α := Localization.Away b ⊗[k] Localization.Away a)
        (β := Localization.Away (a ⊗ₜ[k] b)) e.symm.toMulEquiv (hChart a ha b hb)
    exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end EValuesFactorization
