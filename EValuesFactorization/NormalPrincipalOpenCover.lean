import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! Normality from a covering family of principal charts. -/

noncomputable section

open scoped nonZeroDivisors

namespace EValuesFactorization

/-- A domain is normal if it is covered by normal principal localizations. -/
theorem isIntegrallyClosed_of_normal_principalOpens {R : Type*} [CommRing R] [IsDomain R]
    (s : Set R) (hs : Ideal.span s = ⊤)
    (hChart : ∀ x ∈ s, IsIntegrallyClosed (Localization.Away x)) : IsIntegrallyClosed R := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  obtain ⟨x, hxs, hxp⟩ : ∃ x ∈ s, x ∉ p := by
    by_contra! h
    exact hp.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  let A := Localization.Away x
  let B := Localization.AtPrime p
  let M := Submonoid.powers x
  let N := p.primeCompl
  have hMN : M ≤ N := Submonoid.powers_le.mpr hxp
  letI : Algebra A B := IsLocalization.localizationAlgebraOfSubmonoidLe A B M N hMN
  letI : IsScalarTower R A B := IsLocalization.localization_isScalarTower_of_submonoid_le A B M N hMN
  letI : IsLocalization (N.map (algebraMap R A)) B :=
    IsLocalization.isLocalization_of_submonoid_le A B M N hMN
  letI : IsIntegrallyClosed A := hChart x hxs
  have hx : x ≠ 0 := fun h => hxp (h ▸ p.zero_mem)
  have hM : M ≤ R⁰ := by
    rintro y ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hx)
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors R hM
  apply isIntegrallyClosed_of_isLocalization B (N.map (algebraMap R A))
  rintro _ ⟨y, hy, rfl⟩
  have hy₀ : y ≠ 0 := fun h => hy (h ▸ p.zero_mem)
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  simpa only [map_zero] using (IsLocalization.injective A hM).ne hy₀

end EValuesFactorization
