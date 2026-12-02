import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-! Coefficient differentiation leaves the independent Laurent coordinate fixed. -/

noncomputable section

open LaurentPolynomial

namespace EValuesFactorization

private theorem laurentMonomial_mul {A : Type*} [CommRing A] (u v : A) (i j : ℤ) :
    (C u * T i) * (C v * T j) = C (u * v) * T (i + j) := by
  rw [map_mul, T_add]
  ac_rfl

section CoefficientMap

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem laurentCoefficientAddMap_monomial (φ : R →+* S) (a : R) (n : ℤ) :
    Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom (C a * T n : LaurentPolynomial R) =
      (C (φ a) * T n : LaurentPolynomial S) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact Finsupp.mapRange_single (hf := φ.map_zero)

/-- Extension of coefficients preserving the independent Laurent coordinate. -/
def mapLaurentPolynomialCoefficients (φ : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  let ψ : LaurentPolynomial R →+ LaurentPolynomial S := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom
  { ψ with
    map_one' := by
      simpa only [map_one, T_zero, mul_one] using laurentCoefficientAddMap_monomial φ 1 0
    map_mul' := by
      have hMonomial (a : R) (n : ℤ) : ψ (C a * T n) = C (φ a) * T n :=
        laurentCoefficientAddMap_monomial φ a n
      intro f g
      change ψ (f * g) = ψ f * ψ g
      induction f using LaurentPolynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        simp only [add_mul, map_add, h₁, h₂]
      | C_mul_T n a =>
        induction g using LaurentPolynomial.induction_on' with
        | add g₁ g₂ h₁ h₂ =>
          simp only [mul_add, map_add, h₁, h₂]
        | C_mul_T m b =>
          rw [laurentMonomial_mul a b, hMonomial, hMonomial, hMonomial,
            laurentMonomial_mul (φ a) (φ b), map_mul] }

@[simp] theorem mapLaurentPolynomialCoefficients_apply
    (φ : R →+* S) (f : LaurentPolynomial R) (n : ℤ) :
    mapLaurentPolynomialCoefficients φ f n = φ (f n) := rfl

@[simp] theorem mapLaurentPolynomialCoefficients_C_mul_T
    (φ : R →+* S) (a : R) (n : ℤ) :
    mapLaurentPolynomialCoefficients φ (C a * T n) = C (φ a) * T n :=
  laurentCoefficientAddMap_monomial φ a n

end CoefficientMap

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

private def laurentCoefficientAddHom (δ : Derivation K L L) :
    LaurentPolynomial L →+ LaurentPolynomial L :=
  Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom

private theorem laurentCoefficientAddHom_C_mul_T (δ : Derivation K L L) (a : L) (n : ℤ) :
    laurentCoefficientAddHom δ (C a * T n) = C (δ a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact Finsupp.mapRange_single (hf := δ.map_zero)

private theorem laurentCoefficientAddHom_mul (δ : Derivation K L L) (f g : LaurentPolynomial L) :
    laurentCoefficientAddHom δ (f * g) =
      f * laurentCoefficientAddHom δ g + g * laurentCoefficientAddHom δ f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [add_mul, mul_add, map_add, h₁, h₂]
    abel
  | C_mul_T n a =>
    induction g using LaurentPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [add_mul, mul_add, map_add, h₁, h₂]
      abel
    | C_mul_T m b =>
      rw [laurentMonomial_mul a b, laurentCoefficientAddHom_C_mul_T, laurentCoefficientAddHom_C_mul_T,
        laurentCoefficientAddHom_C_mul_T, laurentMonomial_mul, laurentMonomial_mul, add_comm m n, ← add_mul,
        ← map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra K (LaurentPolynomial L)] [IsScalarTower K L (LaurentPolynomial L)]

/-- Differentiate scalars in a Laurent polynomial while keeping its
coordinate fixed. -/
def laurentCoefficientDerivation (δ : Derivation K L L) :
    Derivation K (LaurentPolynomial L) (LaurentPolynomial L) where
  toFun := laurentCoefficientAddHom δ
  map_add' := (laurentCoefficientAddHom δ).map_add
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def c f,
      IsScalarTower.algebraMap_apply K L (LaurentPolynomial L), ← Algebra.smul_def]
    apply Finsupp.ext
    intro n
    change δ (((algebraMap K L) c • f) n) = _
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    exact δ.map_smul c (f n)
  map_one_eq_zero' := by
    simpa only [T_zero, mul_one, map_one, Derivation.map_one_eq_zero, map_zero] using
      laurentCoefficientAddHom_C_mul_T δ 1 0
  leibniz' f g := laurentCoefficientAddHom_mul δ f g

@[simp] theorem laurentCoefficientDerivation_C_mul_T (δ : Derivation K L L) (a : L) (n : ℤ) :
    laurentCoefficientDerivation δ (C a * T n) = C (δ a) * T n :=
  laurentCoefficientAddHom_C_mul_T δ a n

@[simp] theorem laurentCoefficientDerivation_C (δ : Derivation K L L) (a : L) :
    laurentCoefficientDerivation δ (C a) = C (δ a) := by
  simpa only [T_zero, mul_one] using laurentCoefficientDerivation_C_mul_T δ a 0

@[simp] theorem laurentCoefficientDerivation_T (δ : Derivation K L L) (n : ℤ) :
    laurentCoefficientDerivation δ (T n) = 0 := by
  simpa only [map_one, one_mul, Derivation.map_one_eq_zero, map_zero, zero_mul] using
    laurentCoefficientDerivation_C_mul_T δ 1 n

theorem laurentCoefficientDerivation_apply (δ : Derivation K L L) (f : LaurentPolynomial L) (n : ℤ) :
    laurentCoefficientDerivation δ f n = δ (f n) := rfl

end EValuesFactorization
