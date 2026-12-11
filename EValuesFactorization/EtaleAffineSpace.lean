import EValuesFactorization.EtaleAffineVariable
import EValuesFactorization.EtaleLaurentVariable
import EValuesFactorization.NormalPolynomialCharts

/-! Splitting finite étale algebras over affine spaces by induction on the variables. -/

namespace EValuesFactorization

open scoped TensorProduct nonZeroDivisors

noncomputable section

private theorem split_of_baseRingEquiv
    {A B D : Type} [CommRing A] [CommRing B] [CommRing D] [Algebra A D]
    (e : A ≃+* B) :
    letI : Algebra A B := e.toRingHom.toAlgebra
    (∃ q : ℕ, Nonempty (B ⊗[A] D ≃ₐ[B] (Fin q → B))) →
      ∃ q : ℕ, Nonempty (D ≃ₐ[A] (Fin q → A)) := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  let f : B ≃ₐ[A] A := AlgEquiv.ofRingEquiv (f := e.symm) e.symm_apply_apply
  let g : B ⊗[A] D ≃ₐ[A] D :=
    (Algebra.TensorProduct.congr f (AlgEquiv.refl : D ≃ₐ[A] D)).trans
      (Algebra.TensorProduct.lid A D)
  rintro ⟨q, ⟨h⟩⟩
  exact ⟨q, ⟨g.symm.trans ((h.restrictScalars A).trans (AlgEquiv.piCongrRight fun _ => f))⟩⟩

/-- The total ring of fractions of a countable ring is countable. -/
theorem countable_fractionRing (R : Type) [CommRing R] [Countable R] : Countable (FractionRing R) := by
  have h : Function.Surjective (fun a : R × R⁰ => IsLocalization.mk' (FractionRing R) a.1 a.2) := by
    intro x
    obtain ⟨a, s, hs⟩ := IsLocalization.mk'_surjective R⁰ x
    exact ⟨⟨a, s⟩, hs⟩
  exact h.countable

set_option maxHeartbeats 1450000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- Finite étale algebras over affine space over a countable algebraically
closed field of characteristic zero are products of the coordinate ring. -/
theorem finiteEtale_affineSpace_split_of_countable
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k] (n : ℕ)
    (D : Type) [CommRing D] [Algebra (MvPolynomial (Fin n) k) D]
    [Module.Finite (MvPolynomial (Fin n) k) D] [Algebra.Etale (MvPolynomial (Fin n) k) D] :
    ∃ q : ℕ, Nonempty (D ≃ₐ[MvPolynomial (Fin n) k] (Fin q → MvPolynomial (Fin n) k)) := by
  induction n generalizing D with
  | zero =>
      let A := MvPolynomial (Fin 0) k
      let e : A ≃+* k := MvPolynomial.isEmptyRingEquiv k (Fin 0)
      letI : Algebra A k := e.toRingHom.toAlgebra
      exact split_of_baseRingEquiv e (finiteEtale_split_of_isAlgClosed (C := k ⊗[A] D))
  | succ n ih =>
      let R := MvPolynomial (Fin n) k
      let A := MvPolynomial (Fin (n + 1)) k
      let B := Polynomial R
      let e : A ≃+* B := (MvPolynomial.finSuccEquiv k n).toRingEquiv
      letI : Algebra A B := e.toRingHom.toAlgebra
      let C := B ⊗[A] D
      letI : Algebra B C := Algebra.TensorProduct.leftAlgebra
      letI : Countable R := inferInstanceAs (Countable ((Fin n →₀ ℕ) →₀ k))
      letI : Countable (FractionRing R) := countable_fractionRing R
      letI : CharZero (FractionRing R) := charZero_of_injective_algebraMap
        (IsFractionRing.injective R (FractionRing R))
      letI : IsIntegrallyClosed R := isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
      letI : IsIntegrallyClosed B := isIntegrallyClosed_polynomial_of_infinite_field (k := k)
      letI : Algebra B R := (Polynomial.aeval (0 : R)).toRingHom.toAlgebra
      let V := R ⊗[B] C
      letI : Algebra R V := Algebra.TensorProduct.leftAlgebra
      obtain ⟨g⟩ := finiteEtale_affineVariable_scalarModel (R := R) C
      obtain ⟨q, ⟨h⟩⟩ := ih V
      let t := Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) h
      let u := Algebra.TensorProduct.piRight R B B (fun _ : Fin q => R)
      let v := AlgEquiv.piCongrRight fun _ : Fin q => Algebra.TensorProduct.rid R B B
      exact split_of_baseRingEquiv e ⟨q, ⟨g.symm.trans (t.trans (u.trans v))⟩⟩

set_option maxHeartbeats 1300000 in
/-- On a product of an affine space and a one-dimensional torus, a
power map in the torus coordinate splits every finite étale algebra. -/
theorem finiteEtale_affineLaurentLine_split_of_countable
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k] (n : ℕ)
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial (MvPolynomial (Fin n) k)) D]
    [Module.Finite (LaurentPolynomial (MvPolynomial (Fin n) k)) D]
    [Algebra.Etale (LaurentPolynomial (MvPolynomial (Fin n) k)) D] :
    let R := MvPolynomial (Fin n) k
    ∃ (m : ℕ) (_ : 0 < m) (q : ℕ),
      Nonempty (WideE.KummerExtension R m ⊗[LaurentPolynomial R] D ≃ₐ[WideE.KummerExtension R m]
        (Fin q → WideE.KummerExtension R m)) := by
  let R := MvPolynomial (Fin n) k
  letI : Countable R := inferInstanceAs (Countable ((Fin n →₀ ℕ) →₀ k))
  letI : Countable (FractionRing R) := countable_fractionRing R
  letI : CharZero (FractionRing R) := charZero_of_injective_algebraMap
    (IsFractionRing.injective R (FractionRing R))
  letI : IsIntegrallyClosed R := isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
  letI : IsIntegrallyClosed (Polynomial R) := isIntegrallyClosed_polynomial_of_infinite_field (k := k)
  exact finiteEtale_laurentVariable_split_by_power (R := R)
    (fun C => finiteEtale_affineSpace_split_of_countable n C) D

end

end EValuesFactorization
