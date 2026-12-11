import EValuesFactorization.EtaleGeometricSplitDescent
import EValuesFactorization.EtaleLaurentSplit
import EValuesFactorization.LaurentScalarExtension
import WideE.GeneratedPVComparison

/-! Scalar models for finite étale Laurent algebras after a positive power base change. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct

variable {k E : Type} [Field k] [Field E] [Algebra k E]

local instance (priority := 100) laurentModelTensorRightAlgebra {R : Type} [CommRing R] [Algebra k R] :
    Algebra R (E ⊗[k] R) := Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

/-- Evaluation at one in the new Kummer coordinate. -/
def kummerAugmentation (k : Type) [CommRing k] (n : ℕ) : KummerExtension k n →ₐ[k] k :=
  (evalAtOneAlgHom k).comp
    (AlgEquiv.ofRingEquiv (f := KummerExtension.toLaurent k n) fun _ => rfl).toAlgHom

theorem kummerAugmentation_scalarExtension {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (u : KummerExtension R n) :
    letI : Algebra (KummerExtension R n) (KummerExtension S n) := kummerScalarExtensionAlgebra n
    kummerAugmentation S n (algebraMap (KummerExtension R n) (KummerExtension S n) u) =
      algebraMap R S (kummerAugmentation R n u) :=
  evalAtOne_mapLaurentCoefficients (algebraMap R S) (KummerExtension.toLaurent R n u)

set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 150000 in
private def kummerScalarExtensionSplit
    {D : Type} [CommRing D] [Algebra (LaurentPolynomial k) D] (n : ℕ) (I : Type) :
    letI : Algebra (LaurentPolynomial k) (LaurentPolynomial E) := laurentCoefficientAlgebra k E
    (KummerExtension E n ⊗[LaurentPolynomial E] (LaurentPolynomial E ⊗[LaurentPolynomial k] D)
      ≃ₐ[KummerExtension E n] (I → KummerExtension E n)) →
    ((E ⊗[k] KummerExtension k n) ⊗[KummerExtension k n] (KummerExtension k n ⊗[LaurentPolynomial k] D)
      ≃ₐ[E ⊗[k] KummerExtension k n] (I → E ⊗[k] KummerExtension k n)) := by
  let R := LaurentPolynomial k
  let P := LaurentPolynomial E
  let U := KummerExtension k n
  let V := KummerExtension E n
  let T := E ⊗[k] U
  let A := U ⊗[R] D
  letI : Algebra R P := laurentCoefficientAlgebra k E
  letI : Algebra U V := kummerScalarExtensionAlgebra n
  letI : Algebra R V := ((algebraMap P V).comp (algebraMap R P)).toAlgebra
  letI : Algebra R T := ((algebraMap U T).comp (algebraMap R U)).toAlgebra
  letI : IsScalarTower R U T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R U V := kummerScalarExtensionAlgebra_tower n
  letI : IsScalarTower R P V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro split
  let u : T ≃ₐ[U] V := kummerScalarExtensionEquiv n
  let e₀ : T ⊗[U] A ≃ₐ[T] T ⊗[R] D := Algebra.TensorProduct.cancelBaseChange R U T T D
  let e₁ : T ⊗[R] D ≃ₐ[R] V ⊗[R] D :=
    Algebra.TensorProduct.congr (u.restrictScalars R) (AlgEquiv.refl : D ≃ₐ[R] D)
  let e₂ : V ⊗[R] D ≃ₐ[V] V ⊗[P] (P ⊗[R] D) :=
    (Algebra.TensorProduct.cancelBaseChange R P V V D).symm
  let e₃ : (I → V) ≃ₐ[U] (I → T) := AlgEquiv.piCongrRight fun _ => u.symm
  let e := ((((e₀.toRingEquiv.trans e₁.toRingEquiv).trans e₂.toRingEquiv).trans split.toRingEquiv).trans e₃.toRingEquiv)
  refine AlgEquiv.ofRingEquiv (f := e) fun t => ?_
  change e₃ (split (e₂ (e₁ (e₀ (algebraMap T (T ⊗[U] A) t))))) = _
  rw [e₀.commutes]
  change e₃ (split (e₂ (e₁ (t ⊗ₜ[R] (1 : D))))) = _
  rw [show e₁ (t ⊗ₜ[R] (1 : D)) = u t ⊗ₜ[R] (1 : D) from rfl]
  rw [show e₂ (u t ⊗ₜ[R] (1 : D)) = algebraMap V (V ⊗[P] (P ⊗[R] D)) (u t) by
    exact Algebra.TensorProduct.cancelBaseChange_symm_tmul R P V V D (u t) (1 : D)]
  rw [split.commutes]
  funext i
  exact u.symm_apply_apply t

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- Over a countable field of characteristic zero a finite étale Laurent
algebra comes from its fiber at one after a single positive power base change. -/
theorem finiteEtale_laurent_scalarFiber_by_power_of_countable
    {k : Type} [Field k] [CharZero k] [Countable k] (D : Type) [CommRing D]
    [Algebra (LaurentPolynomial k) D] [Module.Finite (LaurentPolynomial k) D]
    [Algebra.Etale (LaurentPolynomial k) D] :
    ∃ (n : ℕ) (_ : 0 < n),
      let U := KummerExtension k n
      letI : Algebra U k := (kummerAugmentation k n).toRingHom.toAlgebra
      let B := U ⊗[LaurentPolynomial k] D
      letI : CommRing B := Algebra.TensorProduct.instCommRing
      letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
      let C := k ⊗[U] B
      letI : CommRing C := Algebra.TensorProduct.instCommRing
      letI : Algebra k C := Algebra.TensorProduct.leftAlgebra
      Nonempty (U ⊗[k] C ≃ₐ[U] B) := by
  let E := AlgebraicClosure k
  letI : Countable E := algebraicClosure_countable k
  letI : IsGalois k E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let R := LaurentPolynomial k
  let P := LaurentPolynomial E
  letI : Algebra R P := laurentCoefficientAlgebra k E
  obtain ⟨n, hn, I, hI, ⟨e⟩⟩ := finiteEtale_laurent_split_by_power_of_countable (K := E) (P ⊗[R] D)
  letI : Finite I := hI
  let U := KummerExtension k n
  let B := U ⊗[R] D
  letI : Algebra U (KummerExtension E n) := kummerScalarExtensionAlgebra n
  letI : IsDomain (KummerExtension E n) := inferInstanceAs (IsDomain (LaurentPolynomial E))
  let u : (E ⊗[k] U) ≃ₐ[U] KummerExtension E n := kummerScalarExtensionEquiv n
  letI : IsDomain (E ⊗[k] U) := Function.Injective.isDomain u u.injective
  letI : Algebra k B := ((algebraMap U B).comp (algebraMap k U)).toAlgebra
  letI : IsScalarTower k U B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.Etale (Polynomial k) R := Algebra.Etale.of_isLocalization_Away (Polynomial.X : Polynomial k)
  letI : IsScalarTower k (Polynomial k) R := IsScalarTower.of_algebraMap_eq fun x => (Polynomial.toLaurent_C x).symm
  letI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  letI : Algebra.FiniteType k U := inferInstanceAs (Algebra.FiniteType k R)
  let r := kummerAugmentation k n
  letI : Algebra U k := r.toRingHom.toAlgebra
  exact ⟨n, hn, nonempty_scalarModelFromFiber_of_geometric_split (E := E) r
    (kummerScalarExtensionSplit n I e)⟩

/-- Over a countable field of characteristic zero a finite étale Laurent
algebra becomes a scalar model after a single positive power base change. -/
theorem finiteEtale_laurent_scalarModel_by_power_of_countable
    {k : Type} [Field k] [CharZero k] [Countable k] (D : Type) [CommRing D]
    [Algebra (LaurentPolynomial k) D] [Module.Finite (LaurentPolynomial k) D]
    [Algebra.Etale (LaurentPolynomial k) D] :
    ∃ (n : ℕ) (_ : 0 < n) (C : Type) (_ : CommRing C) (_ : Algebra k C),
      Module.Finite k C ∧ Algebra.Etale k C ∧
        Nonempty (KummerExtension k n ⊗[k] C ≃ₐ[KummerExtension k n]
          KummerExtension k n ⊗[LaurentPolynomial k] D) := by
  obtain ⟨n, hn, e⟩ := finiteEtale_laurent_scalarFiber_by_power_of_countable (k := k) D
  let U := KummerExtension k n
  letI : Algebra U k := (kummerAugmentation k n).toRingHom.toAlgebra
  exact ⟨n, hn, k ⊗[U] (U ⊗[LaurentPolynomial k] D), inferInstance,
    inferInstance, inferInstance, inferInstance, e⟩

end

end EValuesFactorization
