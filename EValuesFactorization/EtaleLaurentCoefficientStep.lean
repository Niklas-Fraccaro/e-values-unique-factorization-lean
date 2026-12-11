import EValuesFactorization.EtaleLaurentVariable

/-! Combining a Laurent power pullback with an extension of the coefficients. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- Once a Kummer pullback is extended from its evaluation fiber, a coefficient
extension that splits the evaluation fiber splits the full pullback. -/
theorem splitLaurentPullback_of_splitEvaluation
    {R S D : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing D]
    [Algebra (LaurentPolynomial R) D] (n q : ℕ) :
    let P := LaurentPolynomial R
    let U := KummerExtension R n
    let V := KummerExtension S n
    letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
    let B := U ⊗[P] D
    letI : CommRing B := Algebra.TensorProduct.instCommRing
    letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
    let C := R ⊗[U] B
    letI : CommRing C := Algebra.TensorProduct.instCommRing
    letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
    letI : Algebra P (LaurentPolynomial S) := laurentCoefficientAlgebra R S
    letI : Algebra P V := ((algebraMap (LaurentPolynomial S) V).comp
        (algebraMap P (LaurentPolynomial S))).toAlgebra
    (U ⊗[R] C ≃ₐ[U] B) → (S ⊗[R] C ≃ₐ[S] (Fin q → S)) →
      Nonempty (V ⊗[P] D ≃ₐ[V] (Fin q → V)) := by
  let P := LaurentPolynomial R
  let U := KummerExtension R n
  let V := KummerExtension S n
  letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
  let B := U ⊗[P] D
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
  let C := R ⊗[U] B
  letI : CommRing C := Algebra.TensorProduct.instCommRing
  letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
  letI : Algebra P (LaurentPolynomial S) := laurentCoefficientAlgebra R S
  letI : Algebra P V := ((algebraMap (LaurentPolynomial S) V).comp
    (algebraMap P (LaurentPolynomial S))).toAlgebra
  letI : Algebra U V := kummerScalarExtensionAlgebra n
  letI : IsScalarTower P U V := kummerScalarExtensionAlgebra_tower n
  letI : Algebra R V := ((algebraMap S V).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R U V := IsScalarTower.of_algebraMap_eq fun a => by
    change (LaurentPolynomial.C : S →+* LaurentPolynomial S) (algebraMap R S a) =
      mapLaurentCoefficients (algebraMap R S) (LaurentPolynomial.C a)
    rw [mapLaurentCoefficients_C]
  change (U ⊗[R] C ≃ₐ[U] B) → (S ⊗[R] C ≃ₐ[S] (Fin q → S)) →
    Nonempty (V ⊗[P] D ≃ₐ[V] (Fin q → V))
  intro e h
  let c₀ := (Algebra.TensorProduct.cancelBaseChange P U V V D).symm
  let c₁ := Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) e.symm
  let c₂ := Algebra.TensorProduct.cancelBaseChange R U V V C
  let c₃ := (Algebra.TensorProduct.cancelBaseChange R S V V C).symm
  let c₄ := Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) h
  let c₅ := Algebra.TensorProduct.piRight S V V (fun _ : Fin q => S)
  let c₆ := AlgEquiv.piCongrRight fun _ : Fin q => Algebra.TensorProduct.rid S V V
  exact ⟨c₀.trans (c₁.trans (c₂.trans (c₃.trans (c₄.trans (c₅.trans c₆)))))⟩

end

end EValuesFactorization
