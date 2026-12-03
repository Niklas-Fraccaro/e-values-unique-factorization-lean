import EValuesFactorization.BigCellTranslationCover
import Mathlib.RingTheory.RingHom.Unramified

/-! An unramified identity chart and its regular translates suffice for
formal unramifiedness of the entire cover. -/

noncomputable section

open WideE

namespace EValuesFactorization

universe u

variable {k H S : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing S] [Algebra k S]

set_option maxHeartbeats 1300000 in
/-- The translates of the identity chart carry any map property invariant
under isomorphisms of its source and target. -/
theorem exists_translatedIdentityChartCover
    {P : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    (hP : RingHom.RespectsIso @P)
    (j : H →ₐ[k] S) (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (hChart : P ((algebraMap S (Localization.Away (j d))).comp j.toRingHom))
    (lift : ∀ p : H →ₐ[k] k, ∃ E : S ≃ₐ[k] S,
      E.toAlgHom.comp j = j.comp (hopfTranslation p).toAlgHom) :
    ∃ s : Set S, Ideal.span s = ⊤ ∧
      ∀ a : s, P ((algebraMap S (Localization.Away (a : S))).comp j.toRingHom) := by
  let t (p : H →ₐ[k] k) := hopfTranslation p
  let s := Set.range fun p : H →ₐ[k] k => j (t p d)
  have hs : Ideal.span s = ⊤ := by
    have h := congrArg (Ideal.map j.toRingHom) (span_hopfTranslation_eq_top d hd)
    simpa only [s, t, Ideal.map_span, Ideal.map_top, ← Set.range_comp] using h
  refine ⟨s, hs, ?_⟩
  rintro ⟨a, p, rfl⟩
  obtain ⟨E, hE⟩ := lift p
  have hδ : E (j d) = j (t p d) := AlgHom.congr_fun hE d
  let e := IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers (j d)) (T := Submonoid.powers (j (t p d)))
    (Localization.Away (j d)) (Localization.Away (j (t p d))) E
    (by rw [Submonoid.map_powers, hδ])
  let m₀ := (algebraMap S (Localization.Away (j d))).comp j.toRingHom
  let m := (algebraMap S (Localization.Away (j (t p d)))).comp j.toRingHom
  have hm : m = e.toRingEquiv.toRingHom.comp (m₀.comp (t p).symm.toRingEquiv.toRingHom) := by
    apply RingHom.ext
    intro a
    change algebraMap S (Localization.Away (j (t p d))) (j a) =
      e (algebraMap S (Localization.Away (j d)) (j ((t p).symm a)))
    rw [IsLocalization.algEquivOfAlgEquiv_eq]
    have h : E (j ((t p).symm a)) = j (t p ((t p).symm a)) := AlgHom.congr_fun hE _
    rw [h, AlgEquiv.apply_symm_apply]
  change P m
  rw [hm]
  exact hP.1
    (m₀.comp (t p).symm.toRingEquiv.toRingHom) e.toRingEquiv
    (hP.2 m₀ (t p).symm.toRingEquiv hChart)

/-- An unramified identity chart and its regular translates suffice for
formal unramifiedness of the entire cover. -/
theorem formallyUnramified_of_translatedIdentityChart
    (j : H →ₐ[k] S) (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (hChart : ((algebraMap S (Localization.Away (j d))).comp j.toRingHom).FormallyUnramified)
    (lift : ∀ p : H →ₐ[k] k, ∃ E : S ≃ₐ[k] S,
      E.toAlgHom.comp j = j.comp (hopfTranslation p).toAlgHom) :
    j.toRingHom.FormallyUnramified := by
  obtain ⟨s, hs, hLoc⟩ := exists_translatedIdentityChartCover
    RingHom.FormallyUnramified.respectsIso j d hd hChart lift
  exact RingHom.FormallyUnramified.ofLocalizationSpanTarget j.toRingHom s hs hLoc

end EValuesFactorization
