import Mathlib.RingTheory.Flat.EquationalCriterion

/-! Flatness of increasing unions of flat stages. -/

namespace EValuesFactorization

/-- Every finite relation in the union occurs in a common stage, where
flatness supplies a factorization of that relation. -/
theorem flat_of_ascending_submodules {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : ℕ → Submodule R M) (hA : Monotone A) (cover : ∀ x : M, ∃ i, x ∈ A i)
    [∀ i, Module.Flat R (A i)] : Module.Flat R M := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x hEq
  classical
  choose ix hix using fun i : Fin n => cover (x i)
  let j := Finset.univ.sup ix
  let y (i : Fin n) : A j := ⟨x i, hA (Finset.le_sup (Finset.mem_univ i)) (hix i)⟩
  have hy : ∑ i, f i • y i = 0 := by
    apply (A j).subtype_injective
    simpa only [map_sum, map_smul, map_zero] using hEq
  obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  refine ⟨k, a, fun l => (z l : M), ?_, ha⟩
  intro i
  simpa only [map_sum, map_smul] using congrArg (A j).subtype (hz i)

/-- The union of an increasing sequence of flat subalgebras is flat over
their common base ring. -/
theorem flat_of_ascending_subalgebras {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (A : ℕ → Subalgebra R B) (hA : Monotone A) (cover : ∀ x : B, ∃ i, x ∈ A i)
    [∀ i, Module.Flat R (A i)] : Module.Flat R B :=
  flat_of_ascending_submodules (fun i => (A i).toSubmodule) (fun _ _ hij => hA hij) cover

end EValuesFactorization
