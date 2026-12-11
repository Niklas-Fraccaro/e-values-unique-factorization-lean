import EValuesFactorization.AffineLaurentPurity
import EValuesFactorization.EtalePrincipalOpenCover
import EValuesFactorization.LaurentBigCellBaseChange
import EValuesFactorization.PointAutomorphisms
import Mathlib.RingTheory.Localization.InvSubmonoid

/-! Purity from a split Laurent big cell and transitive point automorphisms. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct nonZeroDivisors

set_option maxHeartbeats 1300000 in
/-- Transitivity on rational points makes the automorphism translates of
one nonempty principal chart into a cover. -/
theorem span_bigCellAutomorphisms_eq_top
    {k H : Type} [Field k] [IsAlgClosed k]
    [CommRing H] [IsDomain H] [Algebra k H] [Algebra.FiniteType k H]
    (h : HasTransitivePointAutomorphisms k H)
    (d : H) (hd : d ≠ 0) : Ideal.span (Set.range fun e : H ≃ₐ[k] H => e d) = ⊤ := by
  classical
  let A := Localization.Away d
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors (S := A) H
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  letI : Algebra.FiniteType H A := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers d) A
  letI : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
  letI : m.IsMaximal := hm
  let p := StrictEUnit.maximalIdealPoint (k := k) m
  let q := p.comp (IsScalarTower.toAlgHom k H A)
  have hq : q d ≠ 0 :=
    ((IsLocalization.map_units A ⟨d, Submonoid.mem_powers d⟩).map p.toRingHom).ne_zero
  by_contra ht
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ ht
  letI : I.IsMaximal := hI
  let x := StrictEUnit.maximalIdealPoint (k := k) I
  obtain ⟨e, he⟩ := h x q
  have hMem : e d ∈ I := hle (Ideal.subset_span ⟨e, rfl⟩)
  have hZero : x (e d) = 0 := by
    change e d ∈ RingHom.ker x.toRingHom
    rwa [StrictEUnit.maximalIdealPoint_ker]
  exact hq ((AlgHom.congr_fun he d).symm.trans hZero)

set_option maxHeartbeats 1300000 in
/-- Finite normal covers satisfy purity in codimension one if the base has
a Laurent big cell whose translates cover the spectrum. -/
theorem HasLaurentBigCell.heightOnePurity_of_transitivePointAutomorphisms
    {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing H] [IsDomain H] [Algebra k H] [Algebra.FiniteType k H]
    (h : HasLaurentBigCell k H) (hPoints : HasTransitivePointAutomorphisms k H) :
    HeightOnePurityForFiniteNormalDomains H := by
  obtain ⟨d, hd, hD⟩ := h.exists_heightOnePurity
  let s := Set.range fun e : H ≃ₐ[k] H => e d
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  apply heightOnePurityForFiniteNormalDomains_of_principalOpenCover s
    (span_bigCellAutomorphisms_eq_top hPoints d hd)
  · rintro _ ⟨e, rfl⟩
    exact (map_ne_zero_iff e e.injective).mpr hd
  · rintro _ ⟨e, rfl⟩
    let c := IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers d) (T := Submonoid.powers (e d))
      (Localization.Away d) (Localization.Away (e d)) e
      (Submonoid.map_powers e.toMonoidHom d)
    exact hD.of_ringEquiv c.toRingEquiv

set_option maxHeartbeats 1500000 in
/-- The principal chart cover is preserved by scalar extension, even if
the new field is no longer algebraically closed. -/
theorem HasLaurentBigCell.heightOnePurity_scalarExtension
    {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Countable K] [Algebra k K]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (h : HasLaurentBigCell k A) (hPoints : HasTransitivePointAutomorphisms k A) :
    HeightOnePurityForFiniteNormalDomains (K ⊗[k] A) := by
  obtain ⟨d, hd, r, n, ⟨c⟩⟩ := h.exists_mixedChart
  let B := K ⊗[k] A
  let j : A →ₐ[k] B := Algebra.TensorProduct.includeRight
  let s := Set.range fun e : A ≃ₐ[k] A => j (e d)
  letI : Algebra.FiniteType K B := Algebra.FiniteType.baseChange (R := k) K
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  letI : IsDomain B := tensorProduct_isDomain_of_isAlgClosed
  have hs : Ideal.span s = ⊤ := by
    have hSpan := congrArg (Ideal.map j.toRingHom) (span_bigCellAutomorphisms_eq_top hPoints d hd)
    simpa only [s, Ideal.map_span, Ideal.map_top, ← Set.range_comp] using hSpan
  letI : Module.Free k A := Module.Free.of_divisionRing k A
  letI : Module.Flat k A := Module.Flat.of_free
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  apply heightOnePurityForFiniteNormalDomains_of_principalOpenCover s hs
  · rintro _ ⟨e, rfl⟩
    exact (map_ne_zero_iff j hj).mpr ((map_ne_zero_iff e e.injective).mpr hd)
  · rintro _ ⟨e, rfl⟩
    let c' := IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers d) (T := Submonoid.powers (e d))
      (Localization.Away d) (Localization.Away (e d)) e
      (Submonoid.map_powers e.toMonoidHom d)
    obtain ⟨u⟩ := exists_mixedChart_scalarExtension (Ω := K) (c'.symm.trans c)
    exact (heightOnePurity_affineLaurent_of_countable K r n).of_ringEquiv u.symm.toRingEquiv

end

end EValuesFactorization
