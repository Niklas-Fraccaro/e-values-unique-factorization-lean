import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Tactic.Abel

/-! The Weyl-algebra Fourier automorphism for the Laurent differential module. -/

noncomputable section

namespace EValuesFactorization

inductive WeylGenerator
  | coordinate
  | derivative

open WeylGenerator

private inductive WeylRelation (K : Type*) [CommRing K] :
    FreeAlgebra K WeylGenerator → FreeAlgebra K WeylGenerator → Prop
  | commutation : WeylRelation K
      (FreeAlgebra.ι K derivative * FreeAlgebra.ι K coordinate)
      (FreeAlgebra.ι K coordinate * FreeAlgebra.ι K derivative + 1)

/-- The first Weyl algebra with `∂z = z∂ + 1`. -/
abbrev WeylAlgebra (K : Type*) [CommRing K] := RingQuot (WeylRelation K)

namespace WeylAlgebra

variable (K : Type*) [CommRing K]

private def quotientMap : FreeAlgebra K WeylGenerator →ₐ[K] WeylAlgebra K :=
  RingQuot.mkAlgHom K (WeylRelation K)

def z : WeylAlgebra K := quotientMap K (FreeAlgebra.ι K coordinate)

def differentiation : WeylAlgebra K := quotientMap K (FreeAlgebra.ι K derivative)

theorem partial_mul_z : differentiation K * z K = z K * differentiation K + 1 := by
  simp only [z, differentiation, ← map_mul, ← map_one (quotientMap K), ← map_add]
  exact RingQuot.mkAlgHom_rel K (WeylRelation.commutation (K := K))

variable {A : Type*} [Ring A] [Algebra K A]

private def generatorValues (Z D : A) : WeylGenerator → A
  | coordinate => Z
  | derivative => D

/-- Operators satisfying the Weyl commutation relation define an action of
the Weyl algebra through the corresponding algebra homomorphism. -/
def lift (Z D : A) (h : D * Z = Z * D + 1) : WeylAlgebra K →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (generatorValues Z D), by
    intro x y hxy
    cases hxy
    simpa only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, generatorValues] using h⟩

@[simp] theorem lift_z (Z D : A) (h : D * Z = Z * D + 1) : lift K Z D h (z K) = Z := by
  simp only [lift, z, quotientMap, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, generatorValues]

@[simp] theorem lift_partial (Z D : A) (h : D * Z = Z * D + 1) :
    lift K Z D h (differentiation K) = D := by
  simp only [lift, differentiation, quotientMap, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, generatorValues]

theorem hom_ext (f g : WeylAlgebra K →ₐ[K] A)
    (hz : f (z K) = g (z K)) (hpartial : f (differentiation K) = g (differentiation K)) : f = g := by
  apply RingQuot.ringQuot_ext' K
  apply FreeAlgebra.hom_ext
  funext x
  cases x
  · exact hz
  · exact hpartial

private theorem fourier_relation : z K * (-differentiation K) = (-differentiation K) * z K + 1 := by
  calc
    z K * (-differentiation K) = -(z K * differentiation K) :=
      @mul_neg (WeylAlgebra K) _ _ (z K) (differentiation K)
    _ = -(differentiation K * z K) + 1 := by rw [partial_mul_z]; abel
    _ = (-differentiation K) * z K + 1 := by
      have h : (-differentiation K) * z K = -(differentiation K * z K) :=
        @neg_mul (WeylAlgebra K) _ _ (differentiation K) (z K)
      rw [h]

private theorem inverseFourier_relation : (-z K) * differentiation K = differentiation K * (-z K) + 1 := by
  calc
    (-z K) * differentiation K = -(z K * differentiation K) :=
      @neg_mul (WeylAlgebra K) _ _ (z K) (differentiation K)
    _ = -(differentiation K * z K) + 1 := by rw [partial_mul_z]; abel
    _ = differentiation K * (-z K) + 1 := by
      have h : differentiation K * (-z K) = -(differentiation K * z K) :=
        @mul_neg (WeylAlgebra K) _ _ (differentiation K) (z K)
      rw [h]

/-- Fourier substitution sends `z` to `−∂` and `∂` to `z`, with the inverse
substitution defined on the same Weyl algebra. -/
def fourier : WeylAlgebra K ≃ₐ[K] WeylAlgebra K :=
  AlgEquiv.ofAlgHom
    (lift K (-differentiation K) (z K) (fourier_relation K))
    (lift K (differentiation K) (-z K) (inverseFourier_relation K))
    (by apply hom_ext K <;> simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_z, lift_partial, map_neg, neg_neg])
    (by apply hom_ext K <;> simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_z, lift_partial, map_neg, neg_neg])

@[simp] theorem fourier_z : fourier K (z K) = -differentiation K := lift_z K _ _ _

@[simp] theorem fourier_partial : fourier K (differentiation K) = z K := lift_partial K _ _ _

end WeylAlgebra
end EValuesFactorization
