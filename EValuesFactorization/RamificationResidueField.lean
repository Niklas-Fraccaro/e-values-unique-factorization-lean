import EValuesFactorization.HeightOneRamification
import Mathlib.RingTheory.Localization.FractionRing

/-! Residue extensions of integral maps in the codimension-one criterion. -/

namespace EValuesFactorization

/-- A nonzero element written using a lower uniformizer has upper valuation
equal to its lower exponent times the valuation of that uniformizer. -/
theorem dvr_addVal_map_of_uniformizer
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    (f : R →+* S) {π x : R} (hπ : Irreducible π) (hx : x ≠ 0) :
    ∃ m : ℕ, IsDiscreteValuationRing.addVal R x = m ∧
      IsDiscreteValuationRing.addVal S (f x) = m • IsDiscreteValuationRing.addVal S (f π) := by
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπ
  obtain ⟨u, hu⟩ := hm.symm
  have hx' : x = u * π ^ m := hu.symm.trans (mul_comm _ _)
  have hfx : f x = ((Units.map f.toMonoidHom u : Sˣ) : S) * f π ^ m := by
    rw [hx', map_mul, map_pow]
    rfl
  refine ⟨m, IsDiscreteValuationRing.addVal_def x u hπ m hx', ?_⟩
  rw [hfx, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit,
    zero_add, IsDiscreteValuationRing.addVal_pow]

/-- If the lower uniformizer has upper valuation one, every radical of a
nonzero lower element has degree dividing the lower valuation of that element. -/
theorem dvr_addVal_dvd_of_pow_eq_map
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    (f : R →+* S) {π x : R} (hπ : Irreducible π) (hx : x ≠ 0)
    (hIndex : IsDiscreteValuationRing.addVal S (f π) = 1)
    (n : ℕ) (hn : 0 < n) {y : S} (hy : y ^ n = f x) :
    ∃ m : ℕ, IsDiscreteValuationRing.addVal R x = m ∧ n ∣ m := by
  obtain ⟨m, hm, hMap⟩ := dvr_addVal_map_of_uniformizer f hπ hx
  refine ⟨m, hm, ?_⟩
  have hv : IsDiscreteValuationRing.addVal S (f x) = m := by simpa [hIndex] using hMap
  have hy0 : y ≠ 0 := by
    intro h
    rw [← hy, h, zero_pow hn.ne', IsDiscreteValuationRing.addVal_zero] at hv
    exact ENat.top_ne_coe m hv
  have hFin : IsDiscreteValuationRing.addVal S y ≠ ⊤ := mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hy0
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp hFin
  refine ⟨q, ?_⟩
  rw [← hy, IsDiscreteValuationRing.addVal_pow, ← hq, nsmul_eq_mul] at hv
  exact_mod_cast hv.symm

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

/-- In a prime pair with DVR local rings and residue characteristic zero, the valuation
of a lower uniformizer detects unramifiedness, also over a non-Noetherian base. -/
theorem isUnramifiedAt_iff_addVal_uniformizer_of_integral
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Algebra.EssFiniteType R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [IsDiscreteValuationRing (Localization.AtPrime p)] [IsDiscreteValuationRing (Localization.AtPrime q)]
    [CharZero p.ResidueField] {π : Localization.AtPrime p} (hπ : Irreducible π) :
    Algebra.IsUnramifiedAt R q ↔ IsDiscreteValuationRing.addVal (Localization.AtPrime q)
      (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over π) = 1 := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let f := Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over
  have hf : Function.Injective f := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq p.primeCompl f).2 fun x y => ?_
    refine ⟨congrArg f, fun h => ?_⟩
    simp only [f, Rp, Sq, Localization.localRingHom_to_map] at h
    exact congrArg (algebraMap R Rp) (hinj (IsLocalization.injective Sq q.primeCompl_le_nonZeroDivisors h))
  letI : Algebra Rp Sq := f.toAlgebra
  letI : IsLocalHom (algebraMap Rp Sq) := Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  letI : IsScalarTower R Rp Sq := IsScalarTower.of_algebraMap_eq fun x =>
    (Localization.localRingHom_to_map p q (algebraMap R S) Ideal.LiesOver.over x).symm
  letI : Algebra.EssFiniteType Rp Sq := .of_comp R _ _
  letI : Algebra.IsIntegral p.ResidueField q.ResidueField := isIntegral_residueField_of_isIntegral p q
  letI : Algebra.IsSeparable (IsLocalRing.ResidueField Rp) (IsLocalRing.ResidueField Sq) := by
    change Algebra.IsSeparable p.ResidueField q.ResidueField
    exact Algebra.IsSeparable.of_integral _ _
  refine (show Algebra.IsUnramifiedAt R q ↔ Algebra.FormallyUnramified Rp Sq from
    ⟨fun _ => .of_comp R _ _, fun _ => .comp _ Rp _⟩).trans ?_
  have hne : f π ≠ 0 := by simpa only [map_zero] using hf.ne hπ.ne_zero
  exact formallyUnramified_iff_addVal_uniformizer_eq_one hπ hne

end EValuesFactorization
