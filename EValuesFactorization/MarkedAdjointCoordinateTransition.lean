import EValuesFactorization.DerivedAdjointHopfFunctoriality
import EValuesFactorization.HopfMapRangeDescent
import EValuesFactorization.LiteralDerivedAdjointCoordinates

/-! The adjoint transition restricts to the exact coordinate rings chosen
by the arithmetic construction. -/

namespace EValuesFactorization.HasLiteralDerivedAdjointCoordinates

noncomputable section

open Function WideE

universe u

variable {k H A D E : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E]

/-- Every injective transition of the original reductive charts restricts
to the unique injective transition of their marked adjoint inclusions. -/
theorem existsUnique_transition
    {i : D →ₐc[k] H} (hi : HasLiteralDerivedAdjointCoordinates i) (hInjI : Injective i)
    {j : E →ₐc[k] A} (hj : HasLiteralDerivedAdjointCoordinates j) (hInjJ : Injective j)
    (r : H →ₐc[k] A) (hr : Injective r) :
    ∃! t : D →ₐc[k] E, Injective t ∧ j.comp t = r.comp i := by
  obtain ⟨_, M, hM⟩ := hi
  obtain ⟨_, N, hN⟩ := hj
  letI := M.isHopf.hopfAlgebra
  letI := N.isHopf.hopfAlgebra
  let u := M.transition N r hr
  have hRange : ((r.comp i : D →ₐc[k] A) : D →ₐ[k] A).range ≤ (j : E →ₐ[k] A).range := by
    rintro _ ⟨x, rfl⟩
    let a : M.base := ⟨i x, hM ▸ (show i x ∈ (i : D →ₐ[k] H).range from ⟨x, rfl⟩)⟩
    have ha : (u a : A) = r (i x) := DFunLike.congr_fun (M.transition_square N r hr) a
    change r (i x) ∈ (j : E →ₐ[k] A).range
    rw [hN]
    exact ha ▸ (u a).property
  obtain ⟨t, ht, hInj, _, hUnique⟩ := exists_hopfFactor_of_range_le (r.comp i) j hInjJ hRange
  exact ⟨t, ⟨hInj (hr.comp hInjI), ht⟩, fun t' ht' => hUnique t' ht'.2⟩

end

end EValuesFactorization.HasLiteralDerivedAdjointCoordinates
