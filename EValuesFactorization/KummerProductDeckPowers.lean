import EValuesFactorization.KummerDeckEquiv
import WideE.KummerCoordinates

/-! A cyclic coordinate lift supplies the family of deck branch automorphisms. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

variable {k H : Type*} [Field k] [CommRing H] [Algebra k H] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "S" => KummerExtension k q
local notation "A" => S ⊗[k] H
local notation "z" => KummerExtension.power k q 1
local notation "l" => (Algebra.TensorProduct.includeLeft : S →ₐ[k] A)

private theorem kummerExtension_constAlgHom_ext {B : Type*} [CommRing B] [Algebra k B]
    {f g : S →ₐ[k] B} (h : f z = g z) : f = g := by
  let e : R ≃ₐ[k] S := { (KummerExtension.toLaurent k q).symm with commutes' := fun _ => rfl }
  have hComp : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply WideE.laurentAlgHom_ext
    exact h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact AlgHom.congr_fun hComp y

/-- Every power of the lifted cyclic generator restricts to the corresponding
Kummer deck branch. The coordinate formula determines the whole restriction. -/
theorem kummerProductPowers_restrict (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (E : A ≃ₐ[k] A) (hE : E (l z) = l (algebraMap k S ζ * z)) :
    ∀ (i : Fin q) (a : S), (E ^ i.val) (l a) = l (kummerPrimitiveDeck hq ζ hζ i a) := by
  have hStep : E (l z) = algebraMap k A ζ * l z := by rw [hE, map_mul, (l).commutes]
  have hPow (n : ℕ) : (E ^ n) (l z) = algebraMap k A (ζ ^ n) * l z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ E n, AlgEquiv.mul_apply, hStep, map_mul, AlgEquiv.commutes, ih, ← mul_assoc,
        ← map_mul, pow_succ, mul_comm ζ]
  intro i a
  have hMaps : (E ^ i.val).toAlgHom.comp l =
      (l).comp ((kummerPrimitiveDeck hq ζ hζ i).toAlgHom.restrictScalars k) := by
    apply kummerExtension_constAlgHom_ext
    change (E ^ i.val) (l z) = l (kummerPrimitiveDeck hq ζ hζ i z)
    rw [hPow, kummerPrimitiveDeck_coordinate, map_mul, (l).commutes]
  exact AlgHom.congr_fun hMaps a

/-- A derivation commuting with the first regular step commutes with every
deck step obtained by iteration. -/
theorem derivation_commutes_kummerProductPowers (D : Derivation k A A) (E : A ≃ₐ[k] A)
    (hE : ∀ a, D (E a) = E (D a)) (n : ℕ) (a : A) : D ((E ^ n) a) = (E ^ n) (D a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [pow_succ E n, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hE]

end EValuesFactorization
