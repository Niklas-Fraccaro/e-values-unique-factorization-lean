import EValuesFactorization.SolvableStageAdjointScalar

/-! At the designated solvable stage the literal reductive character
fiber has only scalar coordinates. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k H D T : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]
  [CommRing T] [HopfAlgebra k T]

set_option maxHeartbeats 1300000 in
/-- The finite adjoint map on the original character fiber makes that
fiber scalar whenever the ambient stage has solvable Lie algebra.
The map uses the literal quotient by the given character coordinates,
so its surjectivity applies to the prescribed marked product chart. -/
theorem UnitriangularKernelQuotient.surjective_algebraMap_of_solvable_characterFiber
    [IsSolvable (hopfInvariantDerivations k H)]
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (i : letI := Q.isHopf.hopfAlgebra; D →ₐc[k] Q.base) (hi : Injective i)
    (hKer : letI := Q.isHopf.hopfAlgebra
      (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base))
    (c : letI := Q.isHopf.hopfAlgebra; T →ₐc[k] Q.base)
    (hDom : letI := Q.isHopf.hopfAlgebra; IsDomain (Q.base ⧸ hopfKernelIdeal c))
    (hType : letI := Q.isHopf.hopfAlgebra; Algebra.FiniteType k (Q.base ⧸ hopfKernelIdeal c))
    (hInj : letI := Q.isHopf.hopfAlgebra
      letI := (hopfKernelIdeal_isHopf c).quotientHopf
      Injective ((hopfKernelIdeal_isHopf c).quotientBialgHom.comp i))
    (hFinite : letI := Q.isHopf.hopfAlgebra
      letI := (hopfKernelIdeal_isHopf c).quotientHopf
      (((hopfKernelIdeal_isHopf c).quotientBialgHom.comp i) :
        D →ₐ[k] (Q.base ⧸ hopfKernelIdeal c)).toRingHom.Finite) :
    letI := Q.isHopf.hopfAlgebra
    Surjective (algebraMap k (Q.base ⧸ hopfKernelIdeal c)) := by
  letI : CommRing Q.base := Q.base.toCommRing
  letI : Algebra k Q.base := Q.base.algebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  let S := Q.base ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k S := (hopfKernelIdeal_isHopf c).quotientHopf
  letI : IsDomain S := hDom
  letI : Algebra.FiniteType k S := hType
  let j := (hopfKernelIdeal_isHopf c).quotientBialgHom.comp i
  exact (Q.solvable_adjointCover_scalar hQ i hi hKer j hInj hFinite).2.surjective

end

end EValuesFactorization
