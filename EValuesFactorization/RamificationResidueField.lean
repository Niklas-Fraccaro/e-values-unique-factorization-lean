import EValuesFactorization.HeightOneRamification
import Mathlib.RingTheory.Localization.FractionRing

/-! Residue extensions of integral maps in the codimension-one criterion. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

/-- In an integral extension, the residue-field extension at a prime pair
is algebraic. Each residue is a quotient of images of integral elements. -/
theorem isIntegral_residueField_of_isIntegral
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    Algebra.IsIntegral p.ResidueField q.ResidueField := by
  let e := Ideal.ResidueField.mapₐ p q Ideal.LiesOver.over
  letI : IsScalarTower R p.ResidueField q.ResidueField := IsScalarTower.of_algHom e
  have hInt (x : S) : IsIntegral p.ResidueField (algebraMap S q.ResidueField x) :=
    ((Algebra.IsIntegral.isIntegral (R := R) x).algebraMap).tower_top
  constructor
  intro z
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (S ⧸ q)⁰ z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b : S ⧸ q)
  change z * algebraMap (S ⧸ q) q.ResidueField (b : S ⧸ q) =
    algebraMap (S ⧸ q) q.ResidueField a at hz
  rw [← hx, ← hy, algebraMap_mk, algebraMap_mk] at hz
  have hb : algebraMap (S ⧸ q) q.ResidueField (b : S ⧸ q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (S ⧸ q) q.ResidueField)).2
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  rw [← hy, algebraMap_mk] at hb
  rw [(eq_div_iff hb).mpr hz, div_eq_mul_inv]
  exact (hInt x).mul (hInt y).inv

/-- For an integral map of Noetherian normal domains with characteristic-zero
residue field, the height-one unramifiedness criterion requires only the
uniformizer exponent. -/
theorem isUnramifiedAt_iff_height_one_exponent_one_of_integral
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Algebra R S]
    [Algebra.IsIntegral R S] [Algebra.EssFiniteType R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hp : p.height = 1) (hq : q.height = 1) [CharZero p.ResidueField]
    {π : Localization.AtPrime p} {τ : Localization.AtPrime q} {e : ℕ}
    (hπ : Irreducible π) (hτ : Irreducible τ)
    (he : Associated (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over π)
      (τ ^ e)) :
    Algebra.IsUnramifiedAt R q ↔ e = 1 := by
  letI : Algebra.IsIntegral p.ResidueField q.ResidueField :=
    isIntegral_residueField_of_isIntegral p q
  exact isUnramifiedAt_iff_height_one_exponent_one p q hp hq hπ hτ he

end EValuesFactorization
