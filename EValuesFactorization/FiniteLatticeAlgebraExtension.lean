import EValuesFactorization.LatticeFlat
import Mathlib.RingTheory.Finiteness.Basic

/-! Finite-index changes of character lattices give finite coordinate extensions. -/

noncomputable section

namespace EValuesFactorization

variable {k G H : Type*} [CommRing k] [AddCommGroup G] [AddCommGroup H]

/-- The cosets of the lower lattice supply finiteness of the enlarged
torus coordinates as a module over the original torus coordinates. -/
theorem finite_addMonoidAlgebra_of_finite_latticeQuotient
    (i : G →+ H) (hi : Function.Injective i) [Finite (H ⧸ i.range)] :
    letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
    Module.Finite (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) := by
  let j := i.range.subtype
  letI : Algebra (AddMonoidAlgebra k i.range) (AddMonoidAlgebra k H) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k j).toRingHom.toAlgebra
  letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
  letI : Module.Finite (AddMonoidAlgebra k i.range) (AddMonoidAlgebra k H) :=
    Module.Finite.of_basis (addMonoidAlgebraCosetBasis (k := k) i.range)
  let e : G ≃+ i.range := AddEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  let ψ := AddMonoidAlgebra.domCongr k k e.symm
  apply Module.Finite.of_equiv_equiv ψ.toRingEquiv (RingEquiv.refl _)
  apply RingHom.ext
  intro x
  change ((AddMonoidAlgebra.mapDomainAlgHom k k i).comp ψ.toAlgHom) x =
    (AddMonoidAlgebra.mapDomainAlgHom k k j) x
  rw [show ψ.toAlgHom = AddMonoidAlgebra.mapDomainAlgHom k k e.symm from
      AddMonoidAlgebra.domCongr_toAlgHom k k e.symm]
  change ((AddMonoidAlgebra.mapDomainAlgHom k k i).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k e.symm.toAddMonoidHom)) x = _
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
  have hcomp : i.comp e.symm.toAddMonoidHom = j :=
    AddMonoidHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  rw [hcomp]

end EValuesFactorization
