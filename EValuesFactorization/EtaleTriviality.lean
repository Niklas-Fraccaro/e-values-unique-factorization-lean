import Mathlib.RingTheory.Localization.Integral

/-! The field conclusion of Theorem 12(i) from purity and the splitting of
finite étale algebras. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

/-- The structure map of a domain which is a product of copies of its base
ring is surjective. -/
theorem surjective_algebraMap_of_split_domain {R D I : Type*}
    [CommRing R] [Nontrivial R] [CommRing D] [IsDomain D] [Algebra R D]
    (e : D ≃ₐ[R] (I → R)) : Function.Surjective (algebraMap R D) := by
  classical
  have hne : Nonempty I := by
    by_contra h
    letI : IsEmpty I := not_nonempty_iff.mp h
    exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))
  let i₀ : I := Classical.choice hne
  have hi (i : I) : i = i₀ := by
    by_contra h
    let f (j : I) : R := if j = i then 1 else 0
    let g (j : I) : R := if j = i₀ then 1 else 0
    have hfg : f * g = 0 := by
      funext j
      by_cases hj : j = i
      · simp [f, g, hj, h]
      · simp [f, g, hj]
    have hm : e.symm f * e.symm g = 0 := by rw [← map_mul, hfg, map_zero]
    rcases mul_eq_zero.mp hm with hf | hg
    · have hf' : f = 0 := by simpa using congrArg e hf
      exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [f] using congrFun hf' i)
    · have hg' : g = 0 := by simpa using congrArg e hg
      exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [g] using congrFun hg' i₀)
  intro x
  refine ⟨e x i₀, e.injective ?_⟩
  rw [e.commutes]
  funext i
  rw [hi i]
  rfl

/-- Splitting the normalization of a finite field extension forces the
extension to be trivial. -/
theorem fractionExtension_bijective_of_split_normalization
    (R F L : Type*) [CommRing R] [IsDomain R] [Field F] [Field L]
    [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    [FiniteDimensional F L] {I : Type*} (e : integralClosure R L ≃ₐ[R] (I → R)) :
    Function.Bijective (algebraMap F L) := by
  let D := integralClosure R L
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension F L
  have h := surjective_algebraMap_of_split_domain e
  refine ⟨(algebraMap F L).injective, fun x => ?_⟩
  obtain ⟨p, q, hfrac⟩ := IsLocalization.mk'_surjective (M := nonZeroDivisors D) x
  obtain ⟨a, ha⟩ := h p
  obtain ⟨b, hb⟩ := h (q : D)
  refine ⟨algebraMap R F a / algebraMap R F b, ?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply R F L a, ← IsScalarTower.algebraMap_apply R F L b]
  rw [IsScalarTower.algebraMap_apply R D L a, IsScalarTower.algebraMap_apply R D L b]
  rw [ha, hb, ← IsFractionRing.mk'_eq_div, hfrac]

end

end EValuesFactorization
