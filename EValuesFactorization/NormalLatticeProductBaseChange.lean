import EValuesFactorization.LaurentSplitBaseChange
import EValuesFactorization.LaurentLattice
import EValuesFactorization.NormalFiniteLatticeBaseChange
import EValuesFactorization.NormalPolynomialCharts

/-! Normality over a finite power enlargement followed by freely added lattice coordinates. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Over a normal coefficient algebra, a finite power enlargement with freely added
Laurent coordinates gives a normal domain whenever the resulting tensor is a domain. -/
theorem isIntegrallyClosed_latticeProduct_baseChange
    {k G B ι : Type} [Field k] [CharZero k] [AddCommGroup G] (H : AddSubgroup G) [Finite (G ⧸ H)]
    [Finite ι] [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra k B]
    [Algebra (AddMonoidAlgebra k H) B] [IsScalarTower k (AddMonoidAlgebra k H) B] :
    let g := (AddMonoidHom.inl G (ι →₀ ℤ)).comp H.subtype
    letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k (G × (ι →₀ ℤ))) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k g).toRingHom.toAlgebra
    ∀ [IsDomain (B ⊗[AddMonoidAlgebra k H] AddMonoidAlgebra k (G × (ι →₀ ℤ)))],
      IsIntegrallyClosed (B ⊗[AddMonoidAlgebra k H] AddMonoidAlgebra k (G × (ι →₀ ℤ))) := by
  let W := ι →₀ ℤ
  let R := AddMonoidAlgebra k H
  let A := AddMonoidAlgebra k G
  let U := AddMonoidAlgebra k (G × W)
  let C := AddMonoidAlgebra A W
  let g := (AddMonoidHom.inl G W).comp H.subtype
  let i : R →ₐ[k] A := AddMonoidAlgebra.mapDomainAlgHom k k H.subtype
  let j : A →ₐ[k] U := addMonoidAlgebraProdIncl k G W
  let f : R →ₐ[k] U := AddMonoidAlgebra.mapDomainAlgHom k k g
  letI : Algebra R A := i.toRingHom.toAlgebra
  letI : Algebra A U := j.toRingHom.toAlgebra
  letI : Algebra R U := f.toRingHom.toAlgebra
  change ∀ [IsDomain (B ⊗[R] U)], IsIntegrallyClosed (B ⊗[R] U)
  intro _
  letI : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let θ := addMonoidAlgebraProdEquiv k G W
  have hcomp : j.comp i = f := by
    apply AddMonoidAlgebra.algHom_ext
    intro a
    change Finsupp.mapDomain (AddMonoidHom.inl G W) (Finsupp.mapDomain H.subtype (Finsupp.single a 1)) =
      Finsupp.mapDomain g (Finsupp.single a 1)
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl
  let θ' : U ≃ₐ[R] C := by
    refine { θ.toRingEquiv with commutes' := ?_ }
    intro a
    change θ (f a) = algebraMap A C (i a)
    rw [← AlgHom.congr_fun hcomp a]
    exact θ.commutes (i a)
  let D := A ⊗[R] B
  let E := B ⊗[R] U
  let Y := LaurentLattice ι D
  letI : SMulCommClass R A C := ⟨fun _ _ _ => by simp only [Algebra.smul_def]; ac_rfl⟩
  let e : E ≃+* Y :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) θ').toRingEquiv.trans
      ((Algebra.TensorProduct.comm R B C).toRingEquiv.trans
        ((Algebra.TensorProduct.cancelBaseChange R A A C B).symm.toRingEquiv.trans
          ((Algebra.TensorProduct.comm A C D).toRingEquiv.trans
            (addMonoidAlgebraBaseChangeEquiv A D W).toRingEquiv)))
  letI : IsDomain Y := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hD : Function.Injective (algebraMap D Y) := by
    intro a b h
    change (Finsupp.single (0 : W) a : W →₀ D) = Finsupp.single 0 b at h
    simpa only [Finsupp.single_eq_same] using congrArg (fun z : W →₀ D => z 0) h
  letI : IsDomain D := Function.Injective.isDomain (algebraMap D Y) hD
  let e' := Algebra.TensorProduct.comm R A B
  letI : IsDomain (B ⊗[R] A) := Function.Injective.isDomain e'.symm.toRingHom e'.symm.injective
  letI : IsIntegrallyClosed (B ⊗[R] A) := isIntegrallyClosed_finite_lattice_baseChange H
  letI : IsIntegrallyClosed D := isIntegrallyClosed_of_equiv e'.symm.toRingEquiv
  letI : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
  letI : IsIntegrallyClosed Y := isIntegrallyClosed_localizedPolynomial_of_infinite_field (k := k)
    (laurentMonomialDenominators ι D) (laurentMonomialDenominators_le_nonZeroDivisors ι D)
  exact isIntegrallyClosed_of_equiv (A := Y) (B := E) e.symm

end

end EValuesFactorization
