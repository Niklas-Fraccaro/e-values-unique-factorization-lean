import EValuesFactorization.ActualSemisimpleCoverTransition
import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.LiteralDerivedAdjointCoordinates
import EValuesFactorization.SolvableCharacterFiber
import Mathlib.Algebra.Lie.Killing

/-! Data retained from the arithmetic realization at one character stage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H T : ℕ → Type u} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, CommRing (T n)] [∀ n, HopfAlgebra k (T n)]
  (b : ∀ n, T n →ₐc[k] H n)
  (Marked : ∀ n m, n ≤ m → (H n →ₐc[k] H m) → Prop)

/-- The finite adjoint cover of the reductive quotient, at the same
numerical character fiber and with the original realization in a later stage. -/
structure MarkedSemisimpleStageData (n : ℕ) where
  reductive : UnitriangularKernelQuotient k (H n)
  reductiveData : reductive.HasReductiveMatrixData
  character : letI := reductive.isHopf.hopfAlgebra; T n →ₐc[k] reductive.base
  characterSquare : letI := reductive.isHopf.hopfAlgebra
    reductive.projection.comp character = b n
  adjoint : Type u
  adjointRing : CommRing adjoint
  adjointHopf : letI := adjointRing; HopfAlgebra k adjoint
  adjointDomain : letI := adjointRing; IsDomain adjoint
  adjointFiniteType : letI := adjointRing; letI := adjointHopf; Algebra.FiniteType k adjoint
  adjointKilling : letI := adjointRing; letI := adjointHopf
    IsKilling k (hopfInvariantDerivations k adjoint)
  adjointInclusion : letI := adjointRing; letI := adjointHopf
    letI := reductive.isHopf.hopfAlgebra
    adjoint →ₐc[k] reductive.base
  adjointInjective : letI := adjointRing; letI := adjointHopf; letI := reductive.isHopf.hopfAlgebra
    Injective adjointInclusion
  adjointLieKernel : letI := adjointRing; letI := adjointHopf
    letI := reductive.isHopf.hopfAlgebra
    (hopfInvariantDerivationsMap adjointInclusion).ker =
      center k (hopfInvariantDerivations k reductive.base)
  literalAdjoint : letI := adjointRing; letI := adjointHopf; letI := reductive.isHopf.hopfAlgebra
    HasLiteralDerivedAdjointCoordinates adjointInclusion
  semisimpleDomain : letI := reductive.isHopf.hopfAlgebra
    IsDomain (reductive.base ⧸ hopfKernelIdeal character)
  semisimpleFiniteType : letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    Algebra.FiniteType k (reductive.base ⧸ hopfKernelIdeal character)
  adjointFiberInjective : letI := adjointRing; letI := adjointHopf
    letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    Injective ((hopfKernelIdeal_isHopf character).quotientBialgHom.comp adjointInclusion)
  adjointFiberFinite : letI := adjointRing; letI := adjointHopf
    letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    (((hopfKernelIdeal_isHopf character).quotientBialgHom.comp adjointInclusion :
      adjoint →ₐc[k] (reductive.base ⧸ hopfKernelIdeal character)) :
        adjoint →ₐ[k] (reductive.base ⧸ hopfKernelIdeal character)).toRingHom.Finite
  projection : letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    letI := (hopfKernelIdeal_isHopf (b n)).quotientHopf
    (reductive.base ⧸ hopfKernelIdeal character) →ₐc[k] (H n ⧸ hopfKernelIdeal (b n))
  projectionInjective : letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    letI := (hopfKernelIdeal_isHopf (b n)).quotientHopf
    Injective projection
  projectionSquare : letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    letI := (hopfKernelIdeal_isHopf (b n)).quotientHopf
    projection.comp (hopfKernelIdeal_isHopf character).quotientBialgHom =
      (hopfKernelIdeal_isHopf (b n)).quotientBialgHom.comp reductive.projection
  unitriangular : letI := reductive.isHopf.hopfAlgebra
    letI := (hopfKernelIdeal_isHopf character).quotientHopf
    letI := (hopfKernelIdeal_isHopf (b n)).quotientHopf
    letI := (hopfKernelIdeal_isHopf projection).quotientHopf
    ∃ d, Nonempty (UnitriangularHopfPresentation k
      ((H n ⧸ hopfKernelIdeal (b n)) ⧸ hopfKernelIdeal projection) d)
  cover : Type u
  coverRing : CommRing cover
  coverHopf : letI := coverRing; HopfAlgebra k cover
  coverDomain : letI := coverRing; IsDomain cover
  coverFiniteType : letI := coverRing; letI := coverHopf; Algebra.FiniteType k cover
  covering : letI := adjointRing; letI := adjointHopf; letI := coverRing; letI := coverHopf
    adjoint →ₐc[k] cover
  universal : letI := adjointRing; letI := adjointHopf; letI := coverRing; letI := coverHopf
    IsUniversalFiniteHopfCover covering
  later : ℕ
  later_le : n ≤ later
  transition : H n →ₐc[k] H later
  realization : letI := coverRing; letI := coverHopf; cover →ₐc[k] H later
  realizationSquare : letI := adjointRing; letI := adjointHopf; letI := coverRing; letI := coverHopf
    letI := reductive.isHopf.hopfAlgebra
    realization.comp covering = transition.comp (reductive.projection.comp adjointInclusion)
  marked : Marked n later later_le transition

namespace MarkedSemisimpleStageData

variable {b Marked} {n : ℕ} (X : MarkedSemisimpleStageData b Marked n)

abbrev semisimple : Type u :=
  letI := X.reductive.isHopf.hopfAlgebra
  X.reductive.base ⧸ hopfKernelIdeal X.character

abbrev semisimpleHopf : HopfAlgebra k X.semisimple :=
  letI := X.reductive.isHopf.hopfAlgebra
  (hopfKernelIdeal_isHopf X.character).quotientHopf

abbrev adjointToSemisimple :
    letI := X.adjointRing
    letI := X.adjointHopf
    letI := X.semisimpleHopf
    X.adjoint →ₐc[k] X.semisimple :=
  letI := X.adjointRing
  letI := X.adjointHopf
  letI := X.semisimpleHopf
  letI := X.reductive.isHopf.hopfAlgebra
  (hopfKernelIdeal_isHopf X.character).quotientBialgHom.comp X.adjointInclusion

/-- The adjoint transition is induced by the original reductive coordinate map. -/
def HasAdjointTransition {m : ℕ} (Y : MarkedSemisimpleStageData b Marked m)
    (t : letI := X.adjointRing; letI := X.adjointHopf
         letI := Y.adjointRing; letI := Y.adjointHopf; X.adjoint →ₐc[k] Y.adjoint) : Prop :=
  letI := X.adjointRing
  letI := X.adjointHopf
  letI := Y.adjointRing
  letI := Y.adjointHopf
  letI := X.reductive.isHopf.hopfAlgebra
  letI := Y.reductive.isHopf.hopfAlgebra
  ∃ r : X.reductive.base →ₐc[k] Y.reductive.base,
    Injective r ∧ Y.adjointInclusion.comp t = r.comp X.adjointInclusion

/-- On a marked solvable stage the semisimple coordinates are precisely the scalars. -/
theorem semisimple_scalar_of_solvable [IsDomain (H n)] [Algebra.FiniteType k (H n)]
    [IsSolvable (hopfInvariantDerivations k (H n))] :
    Surjective (algebraMap k X.semisimple) := by
  letI : CommRing X.adjoint := X.adjointRing
  letI : HopfAlgebra k X.adjoint := X.adjointHopf
  letI : IsDomain X.adjoint := X.adjointDomain
  letI : Algebra.FiniteType k X.adjoint := X.adjointFiniteType
  exact X.reductive.surjective_algebraMap_of_solvable_characterFiber X.reductiveData
    X.adjointInclusion X.adjointInjective X.adjointLieKernel X.character
    X.semisimpleDomain X.semisimpleFiniteType X.adjointFiberInjective X.adjointFiberFinite

end MarkedSemisimpleStageData

end

end EValuesFactorization
