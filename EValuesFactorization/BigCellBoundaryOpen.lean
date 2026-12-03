import WideE.BigCellCentralizer
import WideE.ConnectedTensor
import Mathlib.RingTheory.Ideal.Operations

/-! Different boundary equations defining the same open give the same chart. -/

namespace EValuesFactorization

noncomputable section

open WideE

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Boundary multiplicities do not affect the principal open. -/
def awayAlgEquiv_of_radical_eq {a b : A}
    (h : (Ideal.span ({a} : Set A)).radical = (Ideal.span ({b} : Set A)).radical) :
    Localization.Away a ≃ₐ[k] Localization.Away b := by
  have ha : a ∈ (Ideal.span ({b} : Set A)).radical :=
    h ▸ Ideal.le_radical (Ideal.subset_span (by simp))
  have hb : b ∈ (Ideal.span ({a} : Set A)).radical :=
    h.symm ▸ Ideal.le_radical (Ideal.subset_span (by simp))
  have hua : IsUnit (algebraMap A (Localization.Away b) a) := by
    rw [IsLocalization.Away.algebraMap_isUnit_iff b]
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  have hub : IsUnit (algebraMap A (Localization.Away a) b) := by
    rw [IsLocalization.Away.algebraMap_isUnit_iff a]
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  let f := localizationAwayUnitEval (IsScalarTower.toAlgHom k A (Localization.Away b)) a hua
  let g := localizationAwayUnitEval (IsScalarTower.toAlgHom k A (Localization.Away a)) b hub
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · have hh : (f.comp g).toRingHom = (AlgHom.id k (Localization.Away b)).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers b)
      ext c
      change f (g (algebraMap A (Localization.Away b) c)) = algebraMap A (Localization.Away b) c
      simp [f, g]
    exact AlgHom.ext (RingHom.congr_fun hh)
  · have hh : (g.comp f).toRingHom = (AlgHom.id k (Localization.Away a)).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers a)
      ext c
      change g (f (algebraMap A (Localization.Away a) c)) = algebraMap A (Localization.Away a) c
      simp [f, g]
    exact AlgHom.ext (RingHom.congr_fun hh)

section ClosedPoints

variable {F A' : Type*} [Field F] [IsAlgClosed F] [CommRing A'] [Algebra F A']
  [Algebra.FiniteType F A']

/-- A function vanishing at all closed points of a principal hypersurface
belongs to the radical of its defining ideal. -/
theorem mem_radical_span_of_vanishing {a b : A'}
    (h : ∀ p : A' →ₐ[F] F, p b = 0 → p a = 0) : a ∈ (Ideal.span ({b} : Set A')).radical := by
  let I := Ideal.span ({b} : Set A')
  let π := Ideal.Quotient.mkₐ F I
  letI : Algebra.FiniteType F (A' ⧸ I) := Algebra.FiniteType.of_surjective inferInstance
    π (Ideal.Quotient.mkₐ_surjective F I)
  have hNil : IsNilpotent (π a) := isNilpotent_of_eq_zero_at_points (k := F) (fun p => by
    change (p.comp π) a = 0
    apply h (p.comp π)
    change p (π b) = 0
    rw [show π b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I])),
      map_zero])
  obtain ⟨n, hn⟩ := hNil
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp
    (show π (a ^ n) = 0 by rwa [map_pow])⟩

/-- Over algebraically closed constants, an equation for the leading-minor
open can be replaced by a product of the boundary equations by checking their closed points. -/
def awayAlgEquiv_of_same_vanishing {a b : A'}
    (h : ∀ p : A' →ₐ[F] F, p a = 0 ↔ p b = 0) :
    Localization.Away a ≃ₐ[F] Localization.Away b := by
  apply awayAlgEquiv_of_radical_eq
  refine le_antisymm ((Ideal.radical_isRadical _).radical_le_iff.mpr ?_)
    ((Ideal.radical_isRadical _).radical_le_iff.mpr ?_)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_radical_span_of_vanishing (F := F) fun p => (h p).mpr))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_radical_span_of_vanishing (F := F) fun p => (h p).mp))

end ClosedPoints

end

end EValuesFactorization
