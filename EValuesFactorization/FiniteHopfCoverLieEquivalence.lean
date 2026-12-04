import EValuesFactorization.DifferentialCover
import EValuesFactorization.FiniteCoverKernelCentral
import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.HopfKernelLieExact

/-! The differential of a finite connected group cover is an
isomorphism, with its original coordinate map. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k A P : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing P] [HopfAlgebra k P] [IsDomain P] [Algebra.FiniteType k P]

set_option maxHeartbeats 1300000 in
/-- The literal differential of an injective finite coordinate
map is bijective. Its exact kernel is the Lie algebra of the finite
étale identity fiber. -/
theorem hopfInvariantDerivationsMap_bijective_of_injective_finite
    (j : A →ₐc[k] P) (hj : Injective j) (hFinite : (j : A →ₐ[k] P).toRingHom.Finite) :
    Bijective (hopfInvariantDerivationsMap j) := by
  refine ⟨?_, hopfInvariantDerivationsMap_surjective_of_injective j hj⟩
  let W := P ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k W := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : Algebra.Etale k W := coverKernel_etale_of_finite j hFinite
  let d := hopfInvariantDerivationsMap j
  obtain ⟨D, _, hUnique⟩ := existsUnique_derivationOverConstants_of_formallyEtale
    (R := k) (S := W) (0 : Derivation k k k)
  have hZero (X : hopfInvariantDerivations k W) : X = 0 := by
    have hX' : X.val = D := hUnique X.val fun x => by
      simp only [Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have hD' : (0 : Derivation k W W) = D := hUnique 0 fun x => by
      simp only [Derivation.zero_apply, map_zero]
    exact Subtype.ext (hX'.trans hD'.symm)
  change Injective d.toLinearMap
  apply (injective_iff_map_eq_zero d.toLinearMap).mpr
  intro X hX
  obtain ⟨Y, hY⟩ := (hopfInvariantDerivationsMap_exact_kernel j X).mp hX
  rw [hZero Y, LieHom.map_zero] at hY
  exact hY.symm

/-- The canonical Lie isomorphism attached to the original finite cover. -/
def finiteHopfCoverLieEquiv
    (j : A →ₐc[k] P) (hj : Injective j) (hFinite : (j : A →ₐ[k] P).toRingHom.Finite) :
    hopfInvariantDerivations k P ≃ₗ⁅k⁆ hopfInvariantDerivations k A :=
  LieEquiv.ofBijective (hopfInvariantDerivationsMap j)
    (hopfInvariantDerivationsMap_bijective_of_injective_finite j hj hFinite)

@[simp]
theorem finiteHopfCoverLieEquiv_apply
    (j : A →ₐc[k] P) (hj : Injective j) (hFinite : (j : A →ₐ[k] P).toRingHom.Finite)
    (X : hopfInvariantDerivations k P) :
    finiteHopfCoverLieEquiv j hj hFinite X = hopfInvariantDerivationsMap j X := rfl

end

end EValuesFactorization
