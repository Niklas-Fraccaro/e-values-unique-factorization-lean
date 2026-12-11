import WideE.KummerPointSpecialization

/-! Scalar extension of the Laurent line and of its power maps. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct

variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

local instance (priority := 100) laurentTensorRightAlgebra {R : Type} [CommRing R] [Algebra k R] :
    Algebra R (E ⊗[k] R) := Algebra.TensorProduct.rightAlgebra

/-- Extending the coefficients of the Laurent line preserves its original coordinate. -/
def laurentScalarExtension :
    letI : Algebra (LaurentPolynomial k) (LaurentPolynomial E) := laurentCoefficientAlgebra k E
    (E ⊗[k] LaurentPolynomial k) ≃ₐ[LaurentPolynomial k] LaurentPolynomial E := by
  let R := LaurentPolynomial k
  letI : Algebra R (LaurentPolynomial E) := laurentCoefficientAlgebra k E
  let e : E ⊗[k] R ≃ₐ[R] R ⊗[k] E :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm k E R).toRingEquiv) fun _ => rfl
  exact e.trans (laurentCoefficientBaseChange k E)

theorem laurentScalarExtension_tmul (x : E) (p : LaurentPolynomial k) :
    laurentScalarExtension (x ⊗ₜ[k] p) =
      mapLaurentCoefficients (algebraMap k E) p * C x := rfl

/-- The Kummer coordinate is unchanged by coefficient extension. -/
def kummerScalarExtensionAlgebra (n : ℕ) : Algebra (KummerExtension k n) (KummerExtension E n) :=
  ((KummerExtension.toLaurent E n).symm.toRingHom.comp
    ((mapLaurentCoefficients (algebraMap k E)).comp (KummerExtension.toLaurent k n).toRingHom)).toAlgebra

theorem kummerScalarExtensionAlgebra_tower (n : ℕ) :
    letI : Algebra (LaurentPolynomial k) (LaurentPolynomial E) := laurentCoefficientAlgebra k E
    letI : Algebra (KummerExtension k n) (KummerExtension E n) := kummerScalarExtensionAlgebra n
    letI : Algebra (LaurentPolynomial k) (KummerExtension E n) :=
      ((algebraMap (LaurentPolynomial E) (KummerExtension E n)).comp (algebraMap (LaurentPolynomial k)
        (LaurentPolynomial E))).toAlgebra
    IsScalarTower (LaurentPolynomial k) (KummerExtension k n) (KummerExtension E n) := by
  letI : Algebra (LaurentPolynomial k) (LaurentPolynomial E) := laurentCoefficientAlgebra k E
  letI : Algebra (KummerExtension k n) (KummerExtension E n) := kummerScalarExtensionAlgebra n
  letI : Algebra (LaurentPolynomial k) (KummerExtension E n) :=
    ((algebraMap (LaurentPolynomial E) (KummerExtension E n)).comp (algebraMap (LaurentPolynomial k)
      (LaurentPolynomial E))).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro p
  apply (KummerExtension.toLaurent E n).injective
  change kummer E n (mapLaurentCoefficients (algebraMap k E) p) =
    mapLaurentCoefficients (algebraMap k E) (kummer k n p)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T m a => simp only [map_mul, mapLaurentCoefficients_C, mapLaurentCoefficients_T, kummer_C, kummer_T]

/-- The tensor algebra obtained by extending the coefficients of a Kummer
extension has the same power coordinate over the larger field. -/
def kummerScalarExtensionEquiv (n : ℕ) :
    letI : Algebra (KummerExtension k n) (KummerExtension E n) := kummerScalarExtensionAlgebra n
    (E ⊗[k] KummerExtension k n) ≃ₐ[KummerExtension k n] KummerExtension E n := by
  let U := KummerExtension k n
  let V := KummerExtension E n
  letI : Algebra (LaurentPolynomial k) (LaurentPolynomial E) := laurentCoefficientAlgebra k E
  letI : Algebra U V := kummerScalarExtensionAlgebra n
  let e : U ≃ₐ[k] LaurentPolynomial k :=
    AlgEquiv.ofRingEquiv (f := (KummerExtension.toLaurent k n)) fun _ => rfl
  let f := (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[k] E) e).toRingEquiv.trans
    ((laurentScalarExtension (k := k) (E := E)).toRingEquiv.trans (KummerExtension.toLaurent E n).symm)
  refine AlgEquiv.ofRingEquiv (f := f) fun u => ?_
  apply (KummerExtension.toLaurent E n).injective
  change laurentScalarExtension ((1 : E) ⊗ₜ[k] KummerExtension.toLaurent k n u) =
    mapLaurentCoefficients (algebraMap k E) (KummerExtension.toLaurent k n u)
  rw [laurentScalarExtension_tmul, map_one, mul_one]

/-- Extension of the Kummer coordinates also respects the upper coefficient ring. -/
def kummerScalarExtensionEquivOverCoefficients (n : ℕ) :
    E ⊗[k] KummerExtension k n ≃ₐ[E] KummerExtension E n := by
  letI : Algebra (KummerExtension k n) (KummerExtension E n) := kummerScalarExtensionAlgebra n
  let e := kummerScalarExtensionEquiv (k := k) (E := E) n
  refine AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun a => ?_
  apply (KummerExtension.toLaurent E n).injective
  change laurentScalarExtension (a ⊗ₜ[k] (1 : LaurentPolynomial k)) = C a
  rw [laurentScalarExtension_tmul, map_one, one_mul]

end

end EValuesFactorization
