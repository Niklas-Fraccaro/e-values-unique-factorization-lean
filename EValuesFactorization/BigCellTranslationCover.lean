import WideE.HopfSmoothLocus

/-! Translates of any principal open at the identity cover the affine group. -/

noncomputable section

namespace EValuesFactorization

open WideE

variable {k H : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The principal opens obtained by translating the big cell cover the group.
The identity counit witnesses that each rational point lies in the translate
by its inverse. -/
theorem span_hopfTranslation_eq_top (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0) :
    Ideal.span (Set.range fun p : H →ₐ[k] k => hopfTranslation p d) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  letI : m.IsMaximal := hm
  let p := StrictEUnit.maximalIdealPoint (k := k) m
  have hmem : hopfTranslation (hopfInversePoint p) d ∈ m :=
    hle (Ideal.subset_span ⟨hopfInversePoint p, rfl⟩)
  have hp : p (hopfTranslation (hopfInversePoint p) d) = 0 := by
    change hopfTranslation (hopfInversePoint p) d ∈ RingHom.ker p.toRingHom
    rwa [StrictEUnit.maximalIdealPoint_ker]
  have hε := hopfTranslation_counit p (hopfTranslation (hopfInversePoint p) d)
  rw [hopfTranslation_inversePoint, AlgEquiv.apply_symm_apply] at hε
  rw [hopfTranslation_inversePoint] at hp
  exact hd (hε.trans hp)

end EValuesFactorization
