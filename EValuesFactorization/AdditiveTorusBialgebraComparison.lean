import EValuesFactorization.MultiplicativeTorusCoordinates

/-! The additive presentation of an enlarged torus agrees with its literal multiplicative coordinate ring. -/

namespace EValuesFactorization

noncomputable section

variable {k W W' : Type*} [CommRing k] [AddCommGroup W] [AddCommGroup W']

private theorem additiveTorusAlgEquiv_single (a : W) (x : k) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)
      (AddMonoidAlgebra.single a x) = MonoidAlgebra.single (Multiplicative.ofAdd a) x := by
  change Finsupp.equivMapDomain Multiplicative.ofAdd (Finsupp.single a x) = _
  exact Finsupp.equivMapDomain_single _ _ _

/-- Convert the additive presentation of a split torus to its literal
multiplicative monomial coordinates. -/
def additiveTorusToMultiplicativeBialgHom :
    AddMonoidAlgebra k W →ₐc[k] MonoidAlgebra k (Multiplicative W) :=
  BialgHom.ofAlgHom
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).toAlgHom
    (by ext a; simp [additiveTorusAlgEquiv_single])
    (by ext a; simp [additiveTorusAlgEquiv_single])

theorem additiveTorusToMultiplicativeBialgHom_surjective :
    Function.Surjective (additiveTorusToMultiplicativeBialgHom (k := k) (W := W)) :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).surjective

/-- Converting the enlarged torus back to multiplicative coordinates
recovers the monomial inclusion used by the diagonal weight basis. -/
theorem additiveTorusToMultiplicative_comp_enlargement (i : W →+ W') :
    (additiveTorusToMultiplicativeBialgHom (k := k)).comp
        ((AddMonoidAlgebra.mapDomainBialgHom k i).comp multiplicativeTorusToAdditiveBialgHom) =
      MonoidAlgebra.mapDomainBialgHom k i.toMultiplicative := by
  apply BialgHom.coe_algHom_injective
  apply MonoidAlgebra.algHom_ext
  intro m
  change AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W')
      (AddMonoidAlgebra.mapDomain i
        (multiplicativeTorusToAdditiveBialgHom (MonoidAlgebra.single (Multiplicative.ofAdd m.toAdd) 1))) =
    MonoidAlgebra.mapDomain i.toMultiplicative (MonoidAlgebra.single m 1)
  rw [multiplicativeTorusToAdditiveBialgHom_single, AddMonoidAlgebra.mapDomain_single,
    additiveTorusAlgEquiv_single, MonoidAlgebra.mapDomain_single]
  rfl

end

end EValuesFactorization
