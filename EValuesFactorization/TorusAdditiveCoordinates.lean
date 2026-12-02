import EValuesFactorization.TorusCharacterLattice

/-! The additive presentation of split torus coordinates. -/

namespace EValuesFactorization

noncomputable section

variable {k M N : Type*} [CommRing k] [CommGroup M] [CommGroup N]

private theorem toAdditiveAlgEquiv_single (m : M) (a : k) :
    MonoidAlgebra.toAdditiveAlgEquiv (R := k) k M (MonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (Additive.ofMul m) a := by
  change Finsupp.equivMapDomain Additive.ofMul (Finsupp.single m a) = _
  exact Finsupp.equivMapDomain_single _ _ _

/-- Writing a character lattice additively preserves its bialgebra of coordinates. -/
def monoidAlgebraToAdditiveBialgHom :
    MonoidAlgebra k M →ₐc[k] AddMonoidAlgebra k (Additive M) :=
  BialgHom.ofAlgHom
    (MonoidAlgebra.toAdditiveAlgEquiv (R := k) (k := k) (G := M)).toAlgHom
    (by
      ext m
      simp [toAdditiveAlgEquiv_single])
    (by
      ext m
      simp [toAdditiveAlgEquiv_single])

@[simp]
theorem monoidAlgebraToAdditiveBialgHom_single (m : M) (a : k) :
    monoidAlgebraToAdditiveBialgHom (MonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (Additive.ofMul m) a := toAdditiveAlgEquiv_single m a

/-- The change of presentation is natural for homomorphisms of lattices. -/
theorem monoidAlgebraToAdditiveBialgHom_natural (f : M →* N) :
    (monoidAlgebraToAdditiveBialgHom (k := k)).comp (MonoidAlgebra.mapDomainBialgHom k f) =
      (AddMonoidAlgebra.mapDomainBialgHom k f.toAdditive).comp monoidAlgebraToAdditiveBialgHom := by
  apply BialgHom.coe_algHom_injective
  apply MonoidAlgebra.algHom_ext
  intro m
  change monoidAlgebraToAdditiveBialgHom
      (MonoidAlgebra.mapDomain f (MonoidAlgebra.single m (1 : k))) =
    AddMonoidAlgebra.mapDomain f.toAdditive
      (monoidAlgebraToAdditiveBialgHom (MonoidAlgebra.single m (1 : k)))
  rw [MonoidAlgebra.mapDomain_single, monoidAlgebraToAdditiveBialgHom_single,
    monoidAlgebraToAdditiveBialgHom_single, AddMonoidAlgebra.mapDomain_single]
  rfl

end

end EValuesFactorization
