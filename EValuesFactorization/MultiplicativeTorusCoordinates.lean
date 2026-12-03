import EValuesFactorization.TorusAdditiveCoordinates

/-! Retagging the exponents of a split torus preserves its coordinate Hopf algebra. -/

noncomputable section

namespace EValuesFactorization

variable {k W : Type*} [CommRing k] [AddCommGroup W]

/-- In the comparison with the multiplicative tag, the monomial retains the
same underlying exponent. -/
theorem multiplicativeTorusAlgEquiv_symm_single (a : W) (x : k) :
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).symm
      (MonoidAlgebra.single (Multiplicative.ofAdd a) x) = AddMonoidAlgebra.single a x := by
  apply (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).injective
  rw [AlgEquiv.apply_symm_apply]
  change _ = Finsupp.equivMapDomain Multiplicative.ofAdd (Finsupp.single a x)
  exact (Finsupp.equivMapDomain_single _ _ _).symm

/-- The literal additive presentation has the same counit and coproduct. -/
def multiplicativeTorusToAdditiveBialgHom :
    MonoidAlgebra k (Multiplicative W) →ₐc[k] AddMonoidAlgebra k W :=
  BialgHom.ofAlgHom
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).symm.toAlgHom
    (by
      ext m
      have h := multiplicativeTorusAlgEquiv_symm_single (k := k) m.toAdd (1 : k)
      change (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).symm
        (MonoidAlgebra.single m 1) = _ at h
      simp [h])
    (by
      ext m
      have h := multiplicativeTorusAlgEquiv_symm_single (k := k) m.toAdd (1 : k)
      change (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := W)).symm
        (MonoidAlgebra.single m 1) = _ at h
      simp [h])

theorem multiplicativeTorusToAdditiveBialgHom_single (a : W) (x : k) :
    multiplicativeTorusToAdditiveBialgHom (MonoidAlgebra.single (Multiplicative.ofAdd a) x) =
      AddMonoidAlgebra.single a x :=
  multiplicativeTorusAlgEquiv_symm_single a x

end EValuesFactorization
