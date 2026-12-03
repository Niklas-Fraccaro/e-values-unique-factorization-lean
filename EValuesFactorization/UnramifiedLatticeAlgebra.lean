import EValuesFactorization.UnramifiedUnitPowers
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! A finite-exponent enlargement of a characteristic-zero character lattice is unramified. -/

noncomputable section

namespace EValuesFactorization

variable {k G H : Type*} [Field k] [CharZero k] [AddCommGroup G] [AddCommGroup H]

/-- If multiplying characters by a common positive integer puts them in
the image of the lower lattice, the enlarged torus is unramified over the lower torus. -/
theorem formallyUnramified_addMonoidAlgebra_of_latticeMultiple
    (i : G →+ H) (n : ℕ) (hn : n ≠ 0) (hRange : ∀ x : H, n • x ∈ i.range) :
    letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
    Algebra.FormallyUnramified (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) := by
  let R := AddMonoidAlgebra k G
  let S := AddMonoidAlgebra k H
  let φ : R →ₐ[k] S := AddMonoidAlgebra.mapDomainAlgHom k k i
  letI : Algebra R S := φ.toRingHom.toAlgebra
  let s : Set S := Set.range fun x : H => AddMonoidAlgebra.single x (1 : k)
  let B := Algebra.adjoin R s
  have hB : B = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using AddMonoidAlgebra.induction_on with
    | hM x => exact Algebra.subset_adjoin ⟨x, rfl⟩
    | hadd p q hp hq => exact B.add_mem hp hq
    | hsmul c p hp =>
      rw [Algebra.smul_def]
      apply B.mul_mem _ hp
      rw [← φ.commutes c]
      exact B.algebraMap_mem (algebraMap k R c)
  apply formallyUnramified_of_adjoin_unit_powers s hB
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hRange x
  have hu : IsUnit (AddMonoidAlgebra.single x (1 : k)) :=
    isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-x) 1, by
      simp [AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]⟩
  have hnS : IsUnit (n : S) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map (algebraMap k S)
  refine ⟨n, hu, hnS, AddMonoidAlgebra.single y 1, ?_⟩
  change AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.single y (1 : k)) = _
  rw [AddMonoidAlgebra.mapDomain_single, hy, AddMonoidAlgebra.single_pow, one_pow]

/-- A finite-index enlargement of lattices yields unramified split-torus coordinates. -/
theorem formallyUnramified_addMonoidAlgebra_of_finite_latticeQuotient
    (i : G →+ H) [Finite (H ⧸ i.range)] :
    letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
    Algebra.FormallyUnramified (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) :=
  formallyUnramified_addMonoidAlgebra_of_latticeMultiple i i.range.index
    (Nat.ne_of_gt (Nat.card_pos (α := H ⧸ i.range))) i.range.nsmul_index_mem

end EValuesFactorization
