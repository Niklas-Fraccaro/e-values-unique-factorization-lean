import Mathlib.NumberTheory.NumberField.FinitePlaces

/-! The local integrality criterion for number-field coefficients and the
finite exceptional set for a fixed family of coefficients. -/

noncomputable section

open NumberField IsDedekindDomain WithZeroMulInt

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

/-- An element of a number field is integral if and only if its absolute
value is at most one at every finite place. -/
theorem isIntegral_iff_finitePlace_le_one (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinitePlace K, v x ≤ 1 := by
  constructor
  · intro hx v
    let a : 𝓞 K := ⟨x, hx⟩
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one v.maximalIdeal a
  · intro hx
    have hVal (v : HeightOneSpectrum (𝓞 K)) : v.valuation K x ≤ 1 := by
      have h := hx (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_def',
        NNReal.coe_le_one, toNNReal_le_one_iff (RingOfIntegers.HeightOneSpectrum.one_lt_absNorm_nnreal v)]
        at h
      exact h
    obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hVal
    exact RingOfIntegers.isIntegral_coe a

/-- Only finitely many places can have an absolute value greater than one
on any coefficient in a fixed finite family. -/
theorem exists_finitePlace_exceptional_for_coefficients {ι : Type*} (s : Finset ι) (a : ι → K) :
    ∃ exceptional : Finset (FinitePlace K),
      ∀ v ∉ exceptional, ∀ i ∈ s, v (a i) ≤ 1 := by
  classical
  have hFinite (i : ι) : {v : FinitePlace K | 1 < v (a i)}.Finite := by
    by_cases hi : a i = 0
    · apply (Set.finite_empty : (∅ : Set (FinitePlace K)).Finite).subset
      intro v hv
      change 1 < v (a i) at hv
      rw [hi, map_zero] at hv
      exact (not_lt_of_ge zero_le_one hv).elim
    · exact (FinitePlace.mulSupport_finite hi).subset fun v hv =>
        (ne_of_gt (show 1 < v (a i) from hv))
  refine ⟨s.biUnion (fun i => (hFinite i).toFinset), fun v hv i hi => ?_⟩
  by_contra! h
  exact hv (Finset.mem_biUnion.mpr ⟨i, hi, (hFinite i).mem_toFinset.mpr h⟩)

end EValuesFactorization
