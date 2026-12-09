import EValuesFactorization.FiniteHopfCoverProduct
import EValuesFactorization.UniversalFiniteHopfCoverBaseMap

/-! The factorization of a prescribed universal cover of a finite product. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k D : Type} {I : Type*} [Field k] [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i, CommRing (A i)] [∀ i, HopfAlgebra k (A i)]
  [CommRing D] [HopfAlgebra k D]

variable {P : Type} {U : I → Type} [CharZero k] [IsAlgClosed k]
  [∀ i, IsDomain (A i)] [∀ i, Algebra.FiniteType k (A i)]
  [∀ i, CommRing (U i)] [∀ i, HopfAlgebra k (U i)]
  [∀ i, IsDomain (U i)] [∀ i, Algebra.FiniteType k (U i)]
  [IsDomain D] [Algebra.FiniteType k D]
  [CommRing P] [HopfAlgebra k P] [IsDomain P] [Algebra.FiniteType k P]

set_option maxHeartbeats 4500000 in
/-- The unique lifts of the factor inclusions realize the prescribed
universal cover as the tensor product of the covered factors. -/
theorem exists_finiteProductIso_of_universalFiniteHopfCovers
    (u : ∀ i, A i →ₐc[k] D)
    (hu : Bijective (finiteTensorLift (fun i => (u i : A i →ₐ[k] D))))
    (j : ∀ i, A i →ₐc[k] U i) (hj : ∀ i, IsUniversalFiniteHopfCover (j i))
    (q : D →ₐc[k] P) (hq : IsUniversalFiniteHopfCover q) :
    ∃ g : ∀ i, U i →ₐc[k] P,
      (∀ i, (g i).comp (j i) = q.comp (u i)) ∧
      Bijective (finiteTensorLift (fun i => (g i : U i →ₐ[k] P))) := by
  obtain ⟨π, hπ, hπ'⟩ := exists_finiteHopfProductProjections u hu
  have hLift (i : I) : ∃ g : U i →ₐc[k] P, g.comp (j i) = q.comp (u i) := by
    obtain ⟨g, hg, _, _⟩ := hq.exists_lift_over_baseMap (j i) (hj i).1 (hj i).2.1 (u i)
    exact ⟨g, hg⟩
  have hBack (i : I) : ∃ r : P →ₐc[k] U i, r.comp q = (j i).comp (π i) := by
    obtain ⟨r, hr, _, _⟩ := (hj i).exists_lift_over_baseMap q hq.1 hq.2.1 (π i)
    exact ⟨r, hr⟩
  choose g hg using hLift
  choose r hr using hBack
  letI (i : I) : Module.Finite k (U i ⧸ hopfKernelIdeal (j i)) :=
    coverKernel_finite_of_finite (j i) (hj i).2.1
  letI : Module.Finite k (P ⧸ hopfKernelIdeal q) := coverKernel_finite_of_finite q hq.2.1
  exact ⟨g, hg, finiteTensorLift_bijective_of_coverLifts u hu.2 π hπ hπ' j q g r hg hr⟩

end

end EValuesFactorization
