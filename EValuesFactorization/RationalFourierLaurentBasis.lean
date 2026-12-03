import EValuesFactorization.RationalFourierSolutionLift
import Mathlib.LinearAlgebra.Dimension.Finite

/-! A rational Fourier basis supported on original Laurent vectors. -/

noncomputable section

open scoped Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K

/-- In the actual finite-rank rational Fourier quotient, original Laurent
vectors supply representatives of all entries of a rational basis. -/
theorem exists_rationalFourier_basis_of_laurent_vectors
    (A : Matrix ι ι (LaurentPolynomial K)) [FiniteDimensional F (RationalFourierSpace A)]
    (hRank : Module.finrank F (RationalFourierSpace A) = Fintype.card ι) :
    ∃ basis : Basis ι F (RationalFourierSpace A), ∀ i, ∃ v : ι → LaurentPolynomial K,
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v) := by
  let q := (LinearMap.range (rationalFourierRelation A)).mkQ
  let v : (ι → LaurentPolynomial K) → RationalFourierSpace A := fun u => q (rationalLaurentVectorMap u)
  let S := Submodule.span F (Set.range v)
  have hZero : S.mkQ.comp q = 0 := by
    apply rationalLaurentVectorMap_linearMap_ext
    intro u
    change S.mkQ (v u) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨u, rfl⟩
  have hSMap : S.mkQ = 0 := by
    apply LinearMap.ext
    intro w
    obtain ⟨u, rfl⟩ := (LinearMap.range (rationalFourierRelation A)).mkQ_surjective w
    exact LinearMap.congr_fun hZero u
  have hS : ⊤ ≤ S := by
    rw [← Submodule.ker_mkQ S, hSMap, LinearMap.ker_zero]
  let b := Basis.ofSpan hS
  let b' := (Module.finBasisOfFinrankEq F (RationalFourierSpace A) hRank).reindex
    (Fintype.equivFin ι).symm
  let e := b.indexEquiv b'
  refine ⟨b.reindex e, fun i => ?_⟩
  have hMem : b (e.symm i) ∈ Set.range v := Basis.ofSpan_subset hS ⟨e.symm i, rfl⟩
  obtain ⟨u, hu⟩ := hMem
  refine ⟨u, ?_⟩
  rw [Basis.reindex_apply]
  exact hu.symm

end EValuesFactorization
