import EValuesFactorization.UnramifiedTranslatedCover
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Locus

/-! A finite affine cover is étale when its translated identity charts are étale. -/

noncomputable section

open WideE

namespace EValuesFactorization

universe u

/-- Formal étaleness relative to the algebra defined by the given ring map. -/
def formallyEtaleMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI : Algebra R S := f.toAlgebra
  Algebra.FormallyEtale R S

theorem formallyEtaleMap_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    formallyEtaleMap (algebraMap R S) ↔ Algebra.FormallyEtale R S := by
  delta formallyEtaleMap
  congr!
  exact Algebra.algebra_ext _ _ fun _ => rfl

set_option maxHeartbeats 1300000 in
theorem formallyEtaleMap_respectsIso : RingHom.RespectsIso @formallyEtaleMap := by
  constructor
  · intro R S T _ _ _ f e h
    letI : Algebra R S := f.toAlgebra
    letI : Algebra R T := (e.toRingHom.comp f).toAlgebra
    letI : Algebra.FormallyEtale R S := h
    let E : S ≃ₐ[R] T := { e with commutes' := fun _ => rfl }
    exact Algebra.FormallyEtale.of_equiv E
  · intro R S T _ _ _ f e h
    letI : Algebra R S := e.toRingHom.toAlgebra
    letI : Algebra S T := f.toAlgebra
    letI : Algebra R T := (f.comp e.toRingHom).toAlgebra
    letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra.FormallyEtale S T := h
    let E : R ≃ₐ[R] S := { e with commutes' := fun _ => rfl }
    letI : Algebra.FormallyEtale R R := ⟨fun B _ _ _ _ =>
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Algebra.ofId R B, Subsingleton.elim _ _⟩⟩⟩
    letI : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv E
    exact Algebra.FormallyEtale.comp R S T

variable {k H S : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing S] [Algebra k S]

set_option maxHeartbeats 1700000 in
/-- The finite cover with prescribed translated identity charts is étale.
Finiteness over the finite type lower ring provides finite presentation. -/
theorem etale_of_finite_of_translatedIdentityChart
    (j : H →ₐ[k] S) (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (hFinite : j.toRingHom.Finite)
    (hChart : letI : Algebra H S := j.toRingHom.toAlgebra
      Algebra.FormallyEtale H (Localization.Away (j d)))
    (lift : ∀ p : H →ₐ[k] k, ∃ E : S ≃ₐ[k] S,
      E.toAlgHom.comp j = j.comp (hopfTranslation p).toAlgHom) :
    letI : Algebra H S := j.toRingHom.toAlgebra
    Algebra.Etale H S := by
  letI : Algebra H S := j.toRingHom.toAlgebra
  letI : Module.Finite H S := hFinite
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  letI : Algebra.FinitePresentation H S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hE : formallyEtaleMap ((algebraMap S (Localization.Away (j d))).comp j.toRingHom) := by
    change formallyEtaleMap ((algebraMap S (Localization.Away (j d))).comp (algebraMap H S))
    rw [← IsScalarTower.algebraMap_eq H S (Localization.Away (j d)), formallyEtaleMap_algebraMap]
    exact hChart
  obtain ⟨s, hs, hLoc⟩ := exists_translatedIdentityChartCover formallyEtaleMap_respectsIso j d hd hE lift
  have hUnr : j.toRingHom.FormallyUnramified := by
    apply RingHom.FormallyUnramified.ofLocalizationSpanTarget j.toRingHom s hs
    rintro ⟨a, ha⟩
    have h := hLoc ⟨a, ha⟩
    change formallyEtaleMap ((algebraMap S (Localization.Away a)).comp (algebraMap H S)) at h
    change ((algebraMap S (Localization.Away a)).comp (algebraMap H S)).FormallyUnramified
    rw [← IsScalarTower.algebraMap_eq H S (Localization.Away a), formallyEtaleMap_algebraMap] at h
    rw [← IsScalarTower.algebraMap_eq H S (Localization.Away a), RingHom.formallyUnramified_algebraMap]
    exact (Algebra.FormallyEtale.iff_unramified_and_smooth.mp h).1
  have hSmooth : Algebra.FormallySmooth H S := by
    apply Algebra.smoothLocus_eq_univ_iff.mp
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨a, ha, hx⟩ : ∃ a ∈ s, x ∈ PrimeSpectrum.basicOpen a := by
      simpa using (PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr hs).ge
        (TopologicalSpace.Opens.mem_top x)
    apply Algebra.basicOpen_subset_smoothLocus_iff.mpr _ hx
    have h := hLoc ⟨a, ha⟩
    change formallyEtaleMap ((algebraMap S (Localization.Away a)).comp (algebraMap H S)) at h
    rw [← IsScalarTower.algebraMap_eq H S (Localization.Away a), formallyEtaleMap_algebraMap] at h
    exact (Algebra.FormallyEtale.iff_unramified_and_smooth.mp h).2
  exact ⟨Algebra.FormallyEtale.iff_unramified_and_smooth.mpr ⟨hUnr, hSmooth⟩, inferInstance⟩

end EValuesFactorization
