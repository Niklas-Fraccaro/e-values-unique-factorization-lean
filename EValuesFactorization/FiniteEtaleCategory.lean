import EValuesFactorization.ScalarStageEtale
import Mathlib.CategoryTheory.Equivalence

/-! The category of finite étale algebras and its scalar extension functor. -/

namespace EValuesFactorization

noncomputable section

open CategoryTheory
open scoped TensorProduct

/-- A finite étale algebra with algebra homomorphisms as morphisms. -/
structure FiniteEtaleCat (R : Type) [CommRing R] where
  carrier : Type
  [ring : CommRing carrier]
  [scalars : Algebra R carrier]
  [finite : Module.Finite R carrier]
  [etale : Algebra.Etale R carrier]

attribute [instance] FiniteEtaleCat.ring FiniteEtaleCat.scalars FiniteEtaleCat.finite FiniteEtaleCat.etale

namespace FiniteEtaleCat

variable {R : Type} [CommRing R]

instance : Category (FiniteEtaleCat R) where
  Hom X Y := X.carrier →ₐ[R] Y.carrier
  id X := AlgHom.id R X.carrier
  comp f g := g.comp f

/-- Base change along an algebra of commutative rings, on objects and morphisms. -/
def baseChange (K R : Type) [CommRing K] [CommRing R] [Algebra K R] :
    FiniteEtaleCat K ⥤ FiniteEtaleCat R where
  obj X := { carrier := R ⊗[K] X.carrier }
  map f := Algebra.TensorProduct.map (AlgHom.id R R) f
  map_id _ := Algebra.TensorProduct.map_id
  map_comp f g := Algebra.TensorProduct.map_id_comp g f

/-- Scalar extension is an equivalence if every object has a scalar model
and change of scalars gives a bijection on algebra homomorphisms. -/
theorem baseChange_isEquivalence {K : Type} [Field K] [Algebra K R]
    (hModels : HasScalarEtaleModels K R)
    (hHom : ∀ X Y : FiniteEtaleCat K, Function.Bijective
      ((baseChange K R).map : (X ⟶ Y) → ((baseChange K R).obj X ⟶ (baseChange K R).obj Y))) :
    (baseChange K R).IsEquivalence where
  faithful := ⟨fun {X Y} => (hHom X Y).injective⟩
  full := ⟨fun {X Y} => (hHom X Y).surjective⟩
  essSurj := ⟨fun Y => by
    obtain ⟨T, ring, scalars, finite, etale, ⟨e⟩⟩ := hModels Y.carrier
    let X : FiniteEtaleCat K :=
      { carrier := T, ring := ring, scalars := scalars, finite := finite, etale := etale }
    exact ⟨X, ⟨{
      hom := e.toAlgHom
      inv := e.symm.toAlgHom
      hom_inv_id := AlgHom.ext e.symm_apply_apply
      inv_hom_id := AlgHom.ext e.apply_symm_apply }⟩⟩⟩

end FiniteEtaleCat

end

end EValuesFactorization
