import EValuesFactorization.NormalBoundaryPrimes
import Mathlib.RingTheory.Derivation.Basic
import WideE.HopfDominance

/-! A derivative transverse to a boundary divisor certifies order one. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

variable {k H : Type*} [CommRing k] [CommRing H] [Algebra k H] [IsDomain H]

/-- A derivative which does not vanish generically along a prime divisor
proves that an equation vanishes to first order in its local ring. -/
theorem orderOne_of_transverse_boundary (P : Ideal H) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime P)] (D : Derivation k H H)
    {a : H} (ha : a ∈ P) (hD : D a ∉ P) :
    Ideal.span ({algebraMap H (Localization.AtPrime P) a} : Set (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) := by
  let R := Localization.AtPrime P
  let f := algebraMap H R
  have hSq {x : H} (hx : x ∈ P * P) : D x ∈ P := by
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro x hx y hy
      rw [D.leibniz]
      exact Ideal.add_mem P (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem P hx hy
  have hNoSq : f a ∉ maximalIdeal R * maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), ← Ideal.map_mul]
    intro h
    obtain ⟨s, hs, hsa⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (S := R) (P * P) a).mp h
    have hda := hSq hsa
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hda
    have hsa' : s * D a ∈ P := (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ ha)).mp hda
    exact (‹P.IsPrime›.mem_or_mem hsa').elim hs hD
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hMax : maximalIdeal R = Ideal.span ({t} : Set R) := ht.maximalIdeal_eq
  have htMem : t ∈ maximalIdeal R := hMax.symm ▸ Ideal.subset_span (by simp)
  have haMem : f a ∈ maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
    exact Ideal.mem_map_of_mem f ha
  obtain ⟨u, hu⟩ := (Ideal.mem_span_singleton.mp (hMax ▸ haMem) : t ∣ f a)
  have hUnit : IsUnit u := by
    apply (IsLocalRing.not_mem_maximalIdeal).mp
    intro hmem
    exact hNoSq (hu ▸ Ideal.mul_mem_mul htMem hmem)
  change Ideal.span ({f a} : Set R) = maximalIdeal R
  rw [hu, hMax, Ideal.span_singleton_mul_right_unit hUnit]

variable [IsNoetherianRing H] [IsIntegrallyClosed H]

/-- A unique codimension-one boundary component is cut out by a prime
element if the defining equation admits a transverse derivative. -/
theorem prime_of_single_transverse_boundary (P : Ideal H) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime P)] (D : Derivation k H H)
    {a : H} (ha : a ∈ P) (hD : D a ∉ P)
    (hSupport : ∀ (Q : Ideal H) [Q.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime Q) → Q ≠ P → a ∉ Q) : Prime a := by
  have ha₀ : a ≠ 0 := by
    intro he
    exact hD (by rw [he, map_zero]; exact P.zero_mem)
  exact prime_of_single_discreteValuationBoundary ha₀ P
    (orderOne_of_transverse_boundary P D ha hD) hSupport

section Group

open WideE

variable {F A R : Type*} [Field F] [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing R] [Algebra F R]

/-- A family with a transverse derivative at a point of the divisor gives an
invariant derivation on the whole group that detects the divisor. -/
theorem exists_invariantDerivation_of_transversePoint (P : Ideal A) (a : A)
    (f : A →ₐ[F] R) (D : Derivation F R R) (p : R →ₐ[F] F)
    (hp : ∀ b ∈ P, p (f b) = 0) (hD : p (D (f a)) ≠ 0) :
    ∃ E : hopfInvariantDerivations F A, E.val a ∉ P := by
  classical
  letI := hopfCotangent_finiteDimensional F A
  let b := Module.finBasis F (HopfCotangent F A)
  obtain ⟨x, hx⟩ := exists_invariant_derivative_frame b f D
  by_contra h
  push_neg at h
  apply hD
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_mul, hp _ (h (hopfLieVectorInvariantDerivations (b.coord i))), mul_zero]

end Group

end

end EValuesFactorization
