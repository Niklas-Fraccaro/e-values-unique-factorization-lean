import EValuesFactorization.EtaleAffineScalarDescent
import EValuesFactorization.EtaleLaurentLattice

/-! Splitting over the affine and Laurent coordinate models of the big cells. -/

namespace EValuesFactorization

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- Finite étale algebras over a product of an affine space and a torus
split after applying positive powers to the torus coordinates. -/
theorem finiteEtale_affineLaurent_split_by_powers
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k] (r n : ℕ)
    (D : Type) [CommRing D] [Algebra (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) D]
    [Module.Finite (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) D]
    [Algebra.Etale (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) D] :
    ∃ (m : Fin r → ℕ) (_ : ∀ i, 0 < m i) (q : ℕ),
      let R := LaurentLattice (Fin r) k
      let A := MvPolynomial (Fin n) R
      let T := LaurentLatticePowerExtension k r m
      let U := T ⊗[R] A
      letI : Algebra A U := Algebra.TensorProduct.rightAlgebra
      Nonempty (U ⊗[A] D ≃ₐ[U] (Fin q → U)) := by
  let R := LaurentLattice (Fin r) k
  let A := MvPolynomial (Fin n) R
  letI : Countable R := inferInstanceAs (Countable ((Fin r →₀ ℤ) →₀ k))
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing (S := R)
    (laurentMonomialDenominators (Fin r) k) inferInstance
  letI : IsIntegrallyClosed (MvPolynomial (Fin r) k) :=
    isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
  letI : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R
    (laurentMonomialDenominators (Fin r) k) (laurentMonomialDenominators_le_nonZeroDivisors (Fin r) k)
  obtain ⟨C, hC, hAlg, hFinite, hEtale, ⟨e⟩⟩ :=
    finiteEtale_mvPolynomial_scalarModel (k := k) (R := R) n D
  letI : CommRing C := hC
  letI : Algebra R C := hAlg
  letI : Module.Finite R C := hFinite
  letI : Algebra.Etale R C := hEtale
  obtain ⟨m, hm, q, ⟨f⟩⟩ := finiteEtale_laurentLattice_split_by_powers (k := k) r C
  let T := LaurentLatticePowerExtension k r m
  let U := T ⊗[R] A
  letI : Algebra A U := Algebra.TensorProduct.rightAlgebra
  letI : Algebra T U := Algebra.TensorProduct.leftAlgebra
  letI : IsScalarTower R A U := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g₀ := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e.symm
  let g₁ := Algebra.TensorProduct.cancelBaseChange R A U U C
  let g₂ := (Algebra.TensorProduct.cancelBaseChange R T U U C).symm
  let g₃ := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) f
  let g₄ := (Algebra.TensorProduct.piRight T U U (fun _ : Fin q => T)).trans
    (AlgEquiv.piCongrRight fun _ : Fin q => Algebra.TensorProduct.rid T U U)
  exact ⟨m, hm, q, ⟨g₀.trans (g₁.trans (g₂.trans (g₃.trans g₄)))⟩⟩

end EValuesFactorization
