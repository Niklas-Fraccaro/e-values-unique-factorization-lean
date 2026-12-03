import EValuesFactorization.KummerSplitChart

/-! Kummer deck branches are algebra automorphisms over the original Laurent line. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial

variable {k : Type*} [Field k] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "S" => KummerExtension k q

/-- A Kummer algebra map is determined by the image of the new coordinate. -/
theorem kummerExtension_algHom_ext (hq : 0 < q) {B : Type*} [CommRing B] [Algebra R B]
    {f g : S →ₐ[R] B} (h : f (KummerExtension.power k q 1) = g (KummerExtension.power k q 1)) : f = g := by
  let e := KummerExtension.adjoinRootEquiv k q hq
  have hComp : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply AdjoinRoot.algHom_ext
    have he : e (AdjoinRoot.root (KummerExtension.polynomial k q)) = KummerExtension.power k q 1 :=
      KummerExtension.adjoinRootEquiv_root k q hq
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, he] using h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact AlgHom.congr_fun hComp y

private theorem kummerDeckFromRoot_comp_inverse (hq : 0 < q) {a b : k}
    (ha : a ^ q = 1) (hb : b ^ q = 1) (hab : b * a = 1) :
    (kummerDeckFromRoot hq a ha).comp (kummerDeckFromRoot hq b hb) = AlgHom.id R S := by
  apply kummerExtension_algHom_ext hq
  rw [AlgHom.comp_apply, kummerDeckFromRoot_coordinate, map_mul, kummerDeckFromRoot_coordinate]
  have h := ((kummerDeckFromRoot hq a ha).restrictScalars k).commutes b
  change kummerDeckFromRoot hq a ha (algebraMap k S b) = _ at h
  rw [h, ← mul_assoc, ← map_mul, hab, map_one, one_mul, AlgHom.id_apply]

/-- Every Kummer deck evaluation from a unit root of unity is invertible. -/
def kummerDeckEquiv (hq : 0 < q) (a : kˣ) (ha : (a : k) ^ q = 1) : S ≃ₐ[R] S := by
  have hb : ((a⁻¹ : kˣ) : k) ^ q = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, ha, inv_one]
  exact AlgEquiv.ofAlgHom (kummerDeckFromRoot hq a ha) (kummerDeckFromRoot hq (a⁻¹ : kˣ) hb)
    (kummerDeckFromRoot_comp_inverse hq ha hb (by simp))
    (kummerDeckFromRoot_comp_inverse hq hb ha (by simp))

@[simp] theorem kummerDeckEquiv_coordinate (hq : 0 < q) (a : kˣ) (ha : (a : k) ^ q = 1) :
    kummerDeckEquiv hq a ha (KummerExtension.power k q 1) =
      algebraMap k S (a : k) * KummerExtension.power k q 1 :=
  kummerDeckFromRoot_coordinate hq (a : k) ha

/-- The `i`th branch of a primitive Kummer generator, with its exact
automorphism over the original Laurent coordinate. -/
def kummerPrimitiveDeck (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) (i : Fin q) : S ≃ₐ[R] S :=
  kummerDeckEquiv hq (Units.mk0 (ζ ^ i.val) (pow_ne_zero _ (hζ.ne_zero hq.ne'))) (by
    change (ζ ^ i.val) ^ q = 1
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])

@[simp] theorem kummerPrimitiveDeck_coordinate (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (i : Fin q) : kummerPrimitiveDeck hq ζ hζ i (KummerExtension.power k q 1) =
      algebraMap k S (ζ ^ i.val) * KummerExtension.power k q 1 :=
  kummerDeckEquiv_coordinate hq _ _

end EValuesFactorization
