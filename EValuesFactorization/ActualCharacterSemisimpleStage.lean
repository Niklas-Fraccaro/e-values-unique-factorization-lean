import EValuesFactorization.CharacterKernelAdjointFinite
import EValuesFactorization.CharacterKernelReductiveQuotient
import EValuesFactorization.CharacterMapDerivedLie
import EValuesFactorization.FiniteHopfCoverFromKernel
import EValuesFactorization.NumericalCharacterKernelCover
import EValuesFactorization.ReductiveLieAdjointDerivation
import EValuesFactorization.ReductiveQuotientCenterDetection

/-! The character fiber of the actual reductive quotient is integral
and finite over the prescribed adjoint coordinates. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed

universe u

variable {k H D : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- From the literal full character map of the ambient stage, construct
the semisimple character fiber of the same reductive quotient. Its
adjoint projection is finite and carries the given adjoint coordinates.
The map into the ambient character fiber intertwines the original
quotient and preserves its unitriangular kernel presentation. -/
theorem UnitriangularKernelQuotient.exists_finiteAdjointCharacterStage
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (hDetect : Q.CharactersDetectCenter) {Λ : Type u} [AddCommGroup Λ]
    (i : letI := Q.isHopf.hopfAlgebra; D →ₐc[k] Q.base) (hi : Injective i)
    (hAdj : letI := Q.isHopf.hopfAlgebra
      (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base))
    (b : AddMonoidAlgebra k Λ →ₐc[k] H)
    (hFull : ∀ χ : normalizedGrouplikeUnits (k := k) (H := H),
      ∃ a : Λ, b (AddMonoidAlgebra.single a 1) = (χ.val : H))
    [IsDomain (H ⧸ hopfKernelIdeal b)] :
    letI : CommRing Q.base := Q.base.toCommRing
    letI : Algebra k Q.base := Q.base.algebra
    letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
    ∃ c : AddMonoidAlgebra k Λ →ₐc[k] Q.base, Q.projection.comp c = b ∧
      let S := Q.base ⧸ hopfKernelIdeal c
      let J := H ⧸ hopfKernelIdeal b
      letI : HopfAlgebra k S := (hopfKernelIdeal_isHopf c).quotientHopf
      letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf b).quotientHopf
      let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
      let ρ := (hopfKernelIdeal_isHopf b).quotientBialgHom
      let a := π.comp i
      IsDomain S ∧ Algebra.FiniteType k S ∧ Injective a ∧ (a : D →ₐ[k] S).toRingHom.Finite ∧
        ∃ r : S →ₐc[k] J, Injective r ∧ r.comp π = ρ.comp Q.projection ∧
          letI := (hopfKernelIdeal_isHopf r).quotientHopf
          ∃ n, Nonempty (UnitriangularHopfPresentation k (J ⧸ hopfKernelIdeal r) n) := by
  let C := Q.base
  letI : CommRing C := Q.base.toCommRing
  letI : Algebra k C := Q.base.algebra
  letI : HopfAlgebra k C := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k C := Q.finiteType
  letI : IsDomain C := Function.Injective.isDomain Q.base.val Subtype.val_injective
  let q : C →ₐc[k] H := Q.projection
  let V := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf q).quotientHopf
  have hU : ∃ n, Nonempty (UnitriangularHopfPresentation k V n) := Q.unitriangular
  obtain ⟨n, ⟨U⟩⟩ := hU
  have hq : Injective q := Q.projection_injective
  obtain ⟨c, hc⟩ := exists_characterAlgebraFactor_of_bijectiveRestriction b q
    (hopfCharacterRestriction_bijective_of_unitriangularKernel q hq U)
  let S := C ⧸ hopfKernelIdeal c
  let J := H ⧸ hopfKernelIdeal b
  letI : HopfAlgebra k S := (hopfKernelIdeal_isHopf c).quotientHopf
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf b).quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  obtain ⟨r, hr, hMarked, hUnitriangular⟩ := exists_unitriangularCharacterKernelProjection q hq c b hc U
  letI : IsDomain S := Function.Injective.isDomain (r : S →ₐ[k] J) hr
  letI : Algebra.FiniteType k S := Algebra.FiniteType.of_surjective
    (inferInstance : Algebra.FiniteType k C) (π : C →ₐ[k] S)
    (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c))
  let L := hopfInvariantDerivations k C
  letI : FiniteDimensional k (HopfCotangent k C) := hopfCotangent_finiteDimensional k C
  letI : FiniteDimensional k L := (hopfLieVectorInvariantDerivations (k := k) (H := C)).finiteDimensional
  have hSplit : IsCompl (derivedSeries k L 1) (center k L) := by
    obtain ⟨s, hK, hs⟩ := hQ.1
    letI : IsKilling k s := hK
    rw [reductiveDerived_eq_killingComplement s hs]
    exact hs
  have hZero (X : L) (hx : X ∈ center k L) (hxc : hopfInvariantDerivationsMap c X = 0) : X = 0 := by
    apply hDetect X hx
    intro χ
    obtain ⟨a, ha⟩ := hFull (hopfCharacterRestriction q χ)
    let z : AddMonoidAlgebra k Λ := AddMonoidAlgebra.single a 1
    have hχ : c z = (χ.val : C) := by
      apply hq
      change (q.comp c) z = (hopfCharacterRestriction q χ).val.val
      rw [hc]
      exact ha
    have hEval := hopfInvariantDerivationsMap_counit c X z
    rw [hχ, hxc, ZeroMemClass.coe_zero, Derivation.zero_apply, map_zero] at hEval
    exact hEval.symm
  obtain ⟨hAdjInj, hAdjFin⟩ := adjoint_finite_over_characterKernel i hi c hSplit hAdj
    (derivedSeries_le_kernel_of_additive_characterMap c) hZero
  letI := hAdjFin
  have hFinite := finite_of_finiteHopfKernel (π.comp i) hAdjInj
  exact ⟨c, hc, inferInstance, inferInstance, hAdjInj, hFinite, r, hr, hMarked, n, hUnitriangular⟩

section Numerical

local notation "k₀" => WideE.AlgebraicComplex

local instance actualSemisimpleGroundClosed : IsAlgClosed k₀ :=
  stage17_algebraicTaylorField_isAlgClosed

variable {H₀ : Type} [CommRing H₀] [HopfAlgebra k₀ H₀]

/-- Every character of a marked numerical stage occurs literally
in its numerical character map. -/
theorem numericalCharacterGroupBialgHom_contains_characters
    (ev : H₀ →ₐ[k₀] ℂ) (hev : Injective ev)
    (cl : ∀ u : H₀ˣ, IsAlgebraicScalarExp (ev (u : H₀)))
    (χ : normalizedGrouplikeUnits (k := k₀) (H := H₀)) :
    ∃ a : numericalCharacterLattice ev cl,
      numericalCharacterGroupBialgHom ev cl hev (AddMonoidAlgebra.single a 1) = (χ.val : H₀) :=
  ⟨numericalCharacterPhaseEquiv ev cl hev (Additive.ofMul χ),
    numericalCharacterGroupBialgHom_single_phase ev cl hev χ⟩

end Numerical

end

end EValuesFactorization
