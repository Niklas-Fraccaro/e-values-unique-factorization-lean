import EValuesFactorization.CartanCharacterTorus
import EValuesFactorization.CharacterKernelConstantUnitTarget
import EValuesFactorization.HopfKernelMap
import EValuesFactorization.NumericalCharacterLattice
import EValuesFactorization.WidePVGroup

/-! Embed a realized cover into the literal numerical character kernel of
the later value stage. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed

local notation "k₀" => WideE.AlgebraicComplex

variable {A H : Type} [CommRing A] [HopfAlgebra k₀ A] [Algebra.FiniteType k₀ A]
  [CommRing H] [HopfAlgebra k₀ H] [IsDomain H] [Algebra.FiniteType k₀ H]

/-- Numerical evaluation identifies the stage character lattice with the
finite free character lattice of the Hopf domain. -/
theorem finiteType_numericalCharacterAlgebra
    (ev : H →ₐ[k₀] ℂ) (hev : Injective ev)
    (classify : ∀ u : Hˣ, IsAlgebraicScalarExp (ev (u : H))) :
    Algebra.FiniteType k₀ (AddMonoidAlgebra k₀ (numericalCharacterLattice ev classify)) := by
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  obtain ⟨_, _, _, _, _, _, _, n, ⟨basis⟩⟩ := exists_characterDetectingTorus (k := k₀) (H := H)
  let e := (numericalCharacterPhaseEquiv ev classify hev).toIntLinearEquiv
  letI : Module.Finite ℤ (numericalCharacterLattice ev classify) := Module.Finite.of_basis (basis.map e)
  exact AddMonoidAlgebra.finiteType_iff_group_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)

/-- A subalgebra realizing a cover with only scalar units embeds into the
actual character-kernel coordinate ring of the same numerical stage. -/
theorem numericalCharacterKernel_injective_of_constantUnits
    (ev : H →ₐ[k₀] ℂ) (hev : Injective ev)
    (classify : ∀ u : Hˣ, IsAlgebraicScalarExp (ev (u : H)))
    (i : A →ₐc[k₀] H) (hi : Injective i)
    (hUnits : ∀ u : Aˣ, ∃ a : k₀, algebraMap k₀ A a = (u : A)) :
    let b := numericalCharacterGroupBialgHom ev classify hev
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    Injective ((hopfKernelIdeal_isHopf b).quotientBialgHom.comp i) := by
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  letI := finiteType_numericalCharacterAlgebra ev hev classify
  exact actualCharacterKernel_injective_of_constantUnits i hi hUnits
    (numericalCharacterGroupBialgHom ev classify hev)
    (numericalCharacterGroupBialgHom_injective ev classify hev)

/-- Compatibility of numerical evaluation induces the map on the actual
finite-stage kernels, using the inclusion of the numerical phase lattices. -/
def numericalCharacterKernelTransition
    {J : Type} [CommRing J] [HopfAlgebra k₀ J]
    (ev : H →ₐ[k₀] ℂ) (ev' : J →ₐ[k₀] ℂ) (hev : Injective ev) (hev' : Injective ev')
    (classify : ∀ u : Hˣ, IsAlgebraicScalarExp (ev (u : H)))
    (classify' : ∀ u : Jˣ, IsAlgebraicScalarExp (ev' (u : J)))
    (v : H →ₐc[k₀] J) (hv : ev'.comp (v : H →ₐ[k₀] J) = ev) :
    let b := numericalCharacterGroupBialgHom ev classify hev
    let b' := numericalCharacterGroupBialgHom ev' classify' hev'
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    letI := (hopfKernelIdeal_isHopf b').quotientHopf
    (H ⧸ hopfKernelIdeal b) →ₐc[k₀] (J ⧸ hopfKernelIdeal b') :=
  hopfKernelMap _ _ v (AddMonoidAlgebra.mapDomainBialgHom k₀
    (AddSubgroup.inclusion (numericalCharacterLattice_le ev ev' classify classify' v hv)))
    (numericalCharacterGroupBialgHom_natural ev ev' classify classify' hev hev' v hv)

end

end EValuesFactorization
