import EValuesFactorization.DerivedAdjointConstantUnits
import EValuesFactorization.FiniteHopfCoverLieEquivalence
import EValuesFactorization.FiniteHopfKernelOfInjectiveDifferential

/-! At a designated solvable stage the semisimple character factor
and its universal cover have only the ground-field coordinates. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k H D P : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]
  [CommRing P] [HopfAlgebra k P] [IsDomain P] [Algebra.FiniteType k P]

omit [CharZero k] in
set_option maxHeartbeats 1300000 in
/-- An integral affine group with trivial Lie algebra has no
coordinates beyond its ground-field scalars. -/
theorem bijective_algebraMap_of_subsingleton_hopfLie
    [Subsingleton (hopfInvariantDerivations k D)] : Bijective (algebraMap k D) := by
  letI : Module.Finite k D :=
    finite_of_zero_hopfInvariantDerivations (fun _ => Subsingleton.elim _ _)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := D)

omit [IsDomain D] in
set_option maxHeartbeats 1300000 in
/-- The proper derived adjoint quotient of the marked solvable stage
has zero Lie algebra: it is both solvable and Killing by the actual
quotient maps. -/
theorem UnitriangularKernelQuotient.subsingleton_solvable_adjointLie
    [IsSolvable (hopfInvariantDerivations k H)]
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (i : letI := Q.isHopf.hopfAlgebra; D →ₐc[k] Q.base) (hi : Injective i)
    (hAdj : letI := Q.isHopf.hopfAlgebra
      (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base)) :
    Subsingleton (hopfInvariantDerivations k D) := by
  let L := hopfInvariantDerivations k D
  letI : CommRing Q.base := Q.base.toCommRing
  letI : Algebra k Q.base := Q.base.algebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  let q := Q.projection.comp i
  have hq : Injective q := Q.projection_injective.comp hi
  letI : IsSolvable L := (hopfInvariantDerivationsMap_surjective_of_injective q hq).lieAlgebra_isSolvable
  obtain ⟨hK, hSplit⟩ := Q.derived_isKilling_and_isCompl hQ
  letI := hK
  letI : IsKilling k L := derivedAdjointLie_isKilling i hi hSplit hAdj
  letI : FiniteDimensional k (HopfCotangent k D) := hopfCotangent_finiteDimensional k D
  letI : FiniteDimensional k L := (hopfLieVectorInvariantDerivations (k := k) (H := D)).finiteDimensional
  rcases subsingleton_or_nontrivial L with hSub | hNon
  · exact hSub
  · letI := hNon
    exact False.elim ((derivedSeries_lt_top_of_solvable (R := k) (L := L)).ne
      (derivedSeries_eq_top_of_semisimple (k := k) (L := L)))

set_option maxHeartbeats 1300000 in
/-- The adjoint quotient of the chosen solvable stage and every connected
finite cover of that quotient are the scalar coordinate algebra. This
applies both to its reductive character fiber and its universal cover. -/
theorem UnitriangularKernelQuotient.solvable_adjointCover_scalar
    [IsSolvable (hopfInvariantDerivations k H)]
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (i : letI := Q.isHopf.hopfAlgebra; D →ₐc[k] Q.base) (hi : Injective i)
    (hAdj : letI := Q.isHopf.hopfAlgebra
      (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base))
    (j : D →ₐc[k] P) (hj : Injective j) (hFin : (j : D →ₐ[k] P).toRingHom.Finite) :
    Bijective (algebraMap k D) ∧ Bijective (algebraMap k P) := by
  letI := Q.subsingleton_solvable_adjointLie hQ i hi hAdj
  let e := finiteHopfCoverLieEquiv j hj hFin
  letI : Subsingleton (hopfInvariantDerivations k P) :=
    ⟨fun x y => e.injective (Subsingleton.elim (e x) (e y))⟩
  exact ⟨bijective_algebraMap_of_subsingleton_hopfLie, bijective_algebraMap_of_subsingleton_hopfLie⟩

end

end EValuesFactorization
