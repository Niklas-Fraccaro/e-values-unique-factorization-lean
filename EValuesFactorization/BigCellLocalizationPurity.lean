import EValuesFactorization.BigCellPurity
import EValuesFactorization.PolynomialLocalizationPurity

/-! Purity after localizing a ring covered by polynomial–Laurent charts. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1500000 in
private theorem heightOnePurity_of_localization_of_polynomialAway_equiv
    {k ι A S : Type} [Field k] [CharZero k] [Fintype ι]
    [CommRing A] [CommRing S] [IsDomain S] [Algebra A S]
    {d : MvPolynomial ι k} (e : Localization.Away d ≃+* A)
    (M : Submonoid A) [IsLocalization M S] : HeightOnePurityForFiniteNormalDomains S := by
  let P := MvPolynomial ι k
  let D := Localization.Away d
  letI : Algebra P A := (e.toRingHom.comp (algebraMap P D)).toAlgebra
  let e' : D ≃ₐ[P] A := { e with commutes' := fun _ => rfl }
  letI : IsLocalization.Away d A := IsLocalization.isLocalization_of_algEquiv (Submonoid.powers d) e'
  letI : Algebra P S := ((algebraMap A S).comp (algebraMap P A)).toAlgebra
  letI : IsScalarTower P A S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let N := IsLocalization.localizationLocalizationSubmodule (Submonoid.powers d) M
  letI : IsLocalization N S := IsLocalization.localization_localization_isLocalization (Submonoid.powers d) M S
  have hN : N ≤ P⁰ := by
    intro a ha
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hz
    have hu := IsLocalization.map_units S (⟨a, ha⟩ : N)
    exact not_isUnit_zero (by simpa only [hz, map_zero] using hu)
  exact heightOnePurity_of_polynomialLocalization N hN

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- Purity holds after localizing at any nonzero denominators when translates
of a polynomial–Laurent big cell cover the original ring. -/
theorem HasLaurentBigCell.heightOnePurity_localization
    {k H S : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [IsDomain H] [Algebra k H] [Algebra.FiniteType k H]
    [CommRing S] [IsDomain S] [Algebra H S]
    (h : HasLaurentBigCell k H) (hPoints : HasTransitivePointAutomorphisms k H)
    (M : Submonoid H) [IsLocalization M S] (hM : M ≤ H⁰) : HeightOnePurityForFiniteNormalDomains S := by
  obtain ⟨d, hd, r, n, ⟨c⟩⟩ := h.exists_mixedChart
  obtain ⟨t, _, ⟨v⟩, _⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator
    (k := k) (α := Fin n) (ι := Fin r)
  let f := algebraMap H S
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  let s := Set.range fun e : H ≃ₐ[k] H => f (e d)
  have hs : Ideal.span s = ⊤ := by
    have hmap := congrArg (Ideal.map f) (span_bigCellAutomorphisms_eq_top hPoints d hd)
    simpa only [s, Ideal.map_span, Ideal.map_top, ← Set.range_comp] using hmap
  have hsd (e : H ≃ₐ[k] H) : f (e d) ≠ 0 :=
    (map_ne_zero_iff f (IsLocalization.injective _ hM)).mpr ((map_ne_zero_iff e e.injective).mpr hd)
  apply heightOnePurityForFiniteNormalDomains_of_principalOpenCover s hs
  · rintro _ ⟨e, rfl⟩
    exact hsd e
  · rintro _ ⟨e, rfl⟩
    let A := Localization.Away (e d)
    let T := Localization.Away (f (e d))
    let C₁ := S ⊗[H] A
    let C₂ := A ⊗[H] S
    letI : Algebra A C₁ := Algebra.TensorProduct.rightAlgebra
    letI : Algebra S C₂ := Algebra.TensorProduct.rightAlgebra
    letI : IsLocalization.Away (f (e d)) C₂ := by
      have hloc := baseChange_isLocalization (T := A) (B := S) (Submonoid.powers (e d))
      change IsLocalization ((Submonoid.powers (e d)).map (algebraMap H S)) C₂ at hloc
      rwa [Submonoid.map_powers] at hloc
    let w : T ≃ₐ[S] C₂ := IsLocalization.algEquiv (Submonoid.powers (f (e d))) T C₂
    let ρ := (Algebra.TensorProduct.comm H S A).toRingEquiv.trans w.symm.toRingEquiv
    letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors S
      (powers_le_nonZeroDivisors_of_noZeroDivisors (hsd e))
    letI : IsDomain C₁ := ρ.toMulEquiv.isDomain T
    letI : IsLocalization (M.map (algebraMap H A)) C₁ := baseChange_isLocalization M
    let c' := IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers d) (T := Submonoid.powers (e d))
      (Localization.Away d) A e (Submonoid.map_powers e.toMonoidHom d)
    let g : Localization.Away t ≃ₐ[k] A := v.trans (c.symm.trans c')
    exact (heightOnePurity_of_localization_of_polynomialAway_equiv g.toRingEquiv
      (M.map (algebraMap H A))).of_ringEquiv ρ

end

end EValuesFactorization
