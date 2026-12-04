import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Descent of integral elements along an increasing union of subrings. -/

namespace EValuesFactorization

/-- Every integral equation over an increasing union already has all of
its coefficients in one stage. -/
theorem isIntegral_iff_exists_subring_stage {R L : Type*} [CommRing R] [Nontrivial R]
    [CommRing L] [Algebra R L]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i) (x : L) :
    IsIntegral R x ↔ ∃ i, IsIntegral (A i) x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    classical
    have finite_cover (s : Finset R) : ∃ i, ∀ y ∈ s, y ∈ A i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert y s _ ih =>
        obtain ⟨i, hi⟩ := cover y
        obtain ⟨j, hj⟩ := ih
        refine ⟨max i j, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hA (le_max_left i j) hi
        · exact hA (le_max_right i j) (hj z hz)
    obtain ⟨i, hi⟩ := finite_cover p.coeffs
    have hLift : p ∈ Polynomial.lifts (A i).subtype :=
      (Polynomial.lifts_iff_coeffs_subset_range p).mpr fun y hy => ⟨⟨y, hi y hy⟩, rfl⟩
    obtain ⟨q, hq, _, hMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hLift hp
    refine ⟨i, q, hMonic, ?_⟩
    change q.eval₂ (algebraMap (A i) L) x = 0
    rw [IsScalarTower.algebraMap_eq (A i) R L]
    change q.eval₂ ((algebraMap R L).comp (A i).subtype) x = 0
    rw [← Polynomial.eval₂_map, hq]
    exact hx
  · rintro ⟨i, h⟩
    exact h.tower_top

end EValuesFactorization
