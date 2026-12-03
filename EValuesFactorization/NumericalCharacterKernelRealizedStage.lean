import EValuesFactorization.CharacterKernelAdjointFinite
import EValuesFactorization.CharacterMapDerivedLie
import EValuesFactorization.NumericalCharacterKernelCover
import EValuesFactorization.RealizedCharacterKernelFactorial
import EValuesFactorization.ReductiveLieAdjointDerivation
import EValuesFactorization.ReductiveQuotientCenterDetection

/-! Realization of the factorial adjoint cover gives a factorial Hopf
subalgebra containing the original numerical character kernel. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

local instance numericalRealizedStageGroundClosed : IsAlgClosed k₀ :=
  stage17_algebraicTaylorField_isAlgClosed

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {H J D B K : Type}
  [CommRing H] [HopfAlgebra k₀ H] [IsDomain H] [Algebra.FiniteType k₀ H]
  [CommRing J] [HopfAlgebra k₀ J]
  [CommRing D] [HopfAlgebra k₀ D] [IsDomain D] [Algebra.FiniteType k₀ D]
  [CommRing B] [HopfAlgebra k₀ B] [IsDomain B] [Algebra.FiniteType k₀ B]
  [Field K] [Algebra k₀ K]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The literal character kernel of the old stage lies in a factorial
Hopf subalgebra of the literal kernel of the chosen later stage. -/
theorem exists_factorialNumericalCharacterKernelStage
    (Q : UnitriangularKernelQuotient k₀ H) (hQ : Q.HasReductiveMatrixData)
    (hDetect : Q.CharactersDetectCenter)
    (i : letI := Q.isHopf.hopfAlgebra; D →ₐc[k₀] Q.base)
    (hi : Injective i)
    (hAdj : letI := Q.isHopf.hopfAlgebra
      (hopfInvariantDerivationsMap i).ker = center k₀ (hopfInvariantDerivations k₀ Q.base))
    (j : D →ₐc[k₀] B) (hj : Injective j) (hFin : (j : D →ₐ[k₀] B).toRingHom.Finite)
    (hUnits : ∀ u : Dˣ, ∃ a : k₀, algebraMap k₀ D a = (u : D))
    (hB : UniqueFactorizationMonoid B) (hKB : UniqueFactorizationMonoid (K ⊗[k₀] B))
    (t : H →ₐc[k₀] J) (v : B →ₐc[k₀] J)
    (hSquare : letI := Q.isHopf.hopfAlgebra; v.comp j = t.comp (Q.projection.comp i))
    (ev : H →ₐ[k₀] ℂ) (ev' : J →ₐ[k₀] ℂ) (hev : Injective ev) (hev' : Injective ev')
    (cl : ∀ u : Hˣ, IsAlgebraicScalarExp (ev (u : H)))
    (cl' : ∀ u : Jˣ, IsAlgebraicScalarExp (ev' (u : J))) (ht : ev'.comp (t : H →ₐ[k₀] J) = ev)
    [IsDomain (H ⧸ hopfKernelIdeal (numericalCharacterGroupBialgHom ev cl hev))]
    [IsDomain (J ⧸ hopfKernelIdeal (numericalCharacterGroupBialgHom ev' cl' hev'))]
    (ht₀ : Injective (numericalCharacterKernelTransition ev ev' hev hev' cl cl' t ht)) :
    let b := numericalCharacterGroupBialgHom ev cl hev
    let b' := numericalCharacterGroupBialgHom ev' cl' hev'
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    letI := (hopfKernelIdeal_isHopf b').quotientHopf
    ∃ S : Subalgebra k₀ (J ⧸ hopfKernelIdeal b'),
      (numericalCharacterKernelTransition ev ev' hev hev' cl cl' t ht :
        (H ⧸ hopfKernelIdeal b) →ₐ[k₀] (J ⧸ hopfKernelIdeal b')).range ≤ S ∧
      IsFactorialHopfStage K S := by
  let C := Q.base
  letI : HopfAlgebra k₀ C := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k₀ C := Q.finiteType
  letI : IsDomain C := Function.Injective.isDomain Q.base.val Subtype.val_injective
  let q : C →ₐc[k₀] H := Q.projection
  let V := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k₀ V := (hopfKernelIdeal_isHopf q).quotientHopf
  have hU : ∃ n, Nonempty (UnitriangularHopfPresentation k₀ V n) := Q.unitriangular
  obtain ⟨n, ⟨U⟩⟩ := hU
  have hq : Injective q := Q.projection_injective
  let b := numericalCharacterGroupBialgHom ev cl hev
  let b' := numericalCharacterGroupBialgHom ev' cl' hev'
  obtain ⟨c, hc⟩ := exists_characterAlgebraFactor_of_bijectiveRestriction b q
    (hopfCharacterRestriction_bijective_of_unitriangularKernel q hq U)
  let L := hopfInvariantDerivations k₀ C
  letI : FiniteDimensional k₀ (HopfCotangent k₀ C) := hopfCotangent_finiteDimensional k₀ C
  letI : FiniteDimensional k₀ L := (hopfLieVectorInvariantDerivations (k := k₀) (H := C)).finiteDimensional
  have hSplit : IsCompl (derivedSeries k₀ L 1) (center k₀ L) := by
    obtain ⟨S, hK, hCompl⟩ := hQ.1
    letI : IsKilling k₀ S := hK
    rw [reductiveDerived_eq_killingComplement S hCompl]
    exact hCompl
  have hZero (X : L) (hx : X ∈ center k₀ L) (hxc : hopfInvariantDerivationsMap c X = 0) : X = 0 := by
    apply hDetect X hx
    intro χ
    let a : AddMonoidAlgebra k₀ (numericalCharacterLattice ev cl) := AddMonoidAlgebra.single
      (numericalCharacterPhaseEquiv ev cl hev (Additive.ofMul (hopfCharacterRestriction q χ))) 1
    have hχ : c a = (χ.val : C) := by
      apply hq
      change (q.comp c) a = (hopfCharacterRestriction q χ).val.val
      rw [hc]
      exact numericalCharacterGroupBialgHom_single_phase ev cl hev (hopfCharacterRestriction q χ)
    have hEval := hopfInvariantDerivationsMap_counit c X a
    rw [hχ, hxc, ZeroMemClass.coe_zero, Derivation.zero_apply, map_zero] at hEval
    exact hEval.symm
  obtain ⟨hAdjInj, hAdjFin⟩ := adjoint_finite_over_characterKernel i hi c hSplit hAdj
    (derivedSeries_le_kernel_of_additive_characterMap c) hZero
  let w := AddMonoidAlgebra.mapDomainBialgHom k₀
    (AddSubgroup.inclusion (numericalCharacterLattice_le ev ev' cl cl' t ht))
  have hw : t.comp b = b'.comp w :=
    numericalCharacterGroupBialgHom_natural ev ev' cl cl' hev hev' t ht
  exact exists_factorialCharacterKernelStage_of_realizedAdjointCover
    q hq U i j hj hFin hUnits hB hKB t v hSquare c b b' hc w hw hAdjInj hAdjFin ht₀

end

end EValuesFactorization
