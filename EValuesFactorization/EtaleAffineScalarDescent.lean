import EValuesFactorization.EtaleAffineSpace

/-! Removing all affine variables from a finite étale algebra. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

private def scalarModel_of_baseEquiv
    {R A P C D : Type} [CommRing R] [CommRing A] [CommRing P] [CommRing C] [CommRing D]
    [Algebra R A] [Algebra R P] [Algebra R C] [Algebra A D] (e : A ≃ₐ[R] P) :
    letI : Algebra A P := e.toRingEquiv.toRingHom.toAlgebra
    (P ⊗[R] C ≃ₐ[P] (P ⊗[A] D)) → (A ⊗[R] C ≃ₐ[A] D) := by
  letI : Algebra A P := e.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower R A P := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let f : P ≃ₐ[A] A := AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) e.symm_apply_apply
  let g : P ⊗[A] D ≃ₐ[A] D :=
    (Algebra.TensorProduct.congr f (AlgEquiv.refl : D ≃ₐ[A] D)).trans (Algebra.TensorProduct.lid A D)
  let z := Algebra.TensorProduct.congr e (AlgEquiv.refl : C ≃ₐ[R] C)
  let z' : A ⊗[R] C ≃ₐ[A] P ⊗[R] C :=
    AlgEquiv.ofRingEquiv (f := z.toRingEquiv) fun _ => by simp [z]; rfl
  change (P ⊗[R] C ≃ₐ[P] (P ⊗[A] D)) → (A ⊗[R] C ≃ₐ[A] D)
  intro h
  exact z'.trans ((h.restrictScalars A).trans g)

set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Finite étale algebras over a polynomial ring in finitely many variables
over a countable normal coefficient domain of characteristic zero descend
to the coefficient domain. -/
theorem finiteEtale_mvPolynomial_scalarModel
    {k R : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Countable R] (n : ℕ)
    (D : Type) [CommRing D] [Algebra (MvPolynomial (Fin n) R) D]
    [Module.Finite (MvPolynomial (Fin n) R) D] [Algebra.Etale (MvPolynomial (Fin n) R) D] :
    ∃ (C : Type) (hC : CommRing C),
      letI : CommRing C := hC
      ∃ (hAlg : Algebra R C),
        letI : Algebra R C := hAlg
        let A := MvPolynomial (Fin n) R
        Module.Finite R C ∧ Algebra.Etale R C ∧ Nonempty (A ⊗[R] C ≃ₐ[A] D) := by
  induction n generalizing D with
  | zero =>
      let A := MvPolynomial (Fin 0) R
      let e : A ≃ₐ[R] R := MvPolynomial.isEmptyAlgEquiv R (Fin 0)
      letI : Algebra A R := e.toRingEquiv.toRingHom.toAlgebra
      let C := R ⊗[A] D
      letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
      exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance,
        ⟨scalarModel_of_baseEquiv e (Algebra.TensorProduct.lid R C)⟩⟩
  | succ n ih =>
      let Q := MvPolynomial (Fin n) R
      let A := MvPolynomial (Fin (n + 1)) R
      let P := Polynomial Q
      let e : A ≃ₐ[R] P := MvPolynomial.finSuccEquiv R n
      letI : Algebra A P := e.toRingEquiv.toRingHom.toAlgebra
      let D' := P ⊗[A] D
      letI : CommRing D' := Algebra.TensorProduct.instCommRing
      letI : Algebra P D' := Algebra.TensorProduct.leftAlgebra
      letI : Algebra k Q := ((algebraMap R Q).comp (algebraMap k R)).toAlgebra
      letI : IsScalarTower k R Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
      letI : IsIntegrallyClosed Q := isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
      letI : IsIntegrallyClosed P := isIntegrallyClosed_polynomial_of_infinite_field (k := k)
      letI : Countable Q := inferInstanceAs (Countable ((Fin n →₀ ℕ) →₀ R))
      letI : Countable (FractionRing Q) := countable_fractionRing Q
      letI : CharZero Q := charZero_of_injective_algebraMap (algebraMap k Q).injective
      letI : CharZero (FractionRing Q) := charZero_of_injective_algebraMap
        (IsFractionRing.injective Q (FractionRing Q))
      letI : Algebra P Q := (Polynomial.aeval (0 : Q)).toRingHom.toAlgebra
      let W := Q ⊗[P] D'
      letI : CommRing W := Algebra.TensorProduct.instCommRing
      letI : Algebra Q W := Algebra.TensorProduct.leftAlgebra
      obtain ⟨g⟩ := finiteEtale_affineVariable_scalarModel (R := Q) D'
      obtain ⟨C, hC, hAlg, hFin, hEt, ⟨h⟩⟩ := ih W
      letI : CommRing C := hC
      letI : Algebra R C := hAlg
      let f := (Algebra.TensorProduct.cancelBaseChange R Q P P C).symm.trans
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P) h).trans g)
      exact ⟨C, hC, hAlg, hFin, hEt, ⟨scalarModel_of_baseEquiv e f⟩⟩

end

end EValuesFactorization
