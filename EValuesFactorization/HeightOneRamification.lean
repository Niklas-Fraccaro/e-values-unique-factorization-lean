import EValuesFactorization.Ramification
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Unramified.LocalRing

/-! Height-one DVRs and the ramification criterion used on Noetherian stages. -/

namespace EValuesFactorization

open IsLocalRing

/-- A Noetherian normal local ring at a height-one prime is a DVR. -/
theorem isDVR_at_height_one_of_local_properties {R : Type*} [CommRing R] [IsDomain R]
    (p : Ideal R) [p.IsPrime] [IsNoetherianRing (Localization.AtPrime p)]
    [IsIntegrallyClosed (Localization.AtPrime p)] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  let Rp := Localization.AtPrime p
  have hp0 : p ≠ ⊥ := by
    rintro rfl
    rw [Ideal.height_eq_primeHeight] at hp
    change Order.height (⊥ : PrimeSpectrum R) = 1 at hp
    simp at hp
  have hDim : ringKrullDim Rp = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Rp, hp]
    rfl
  letI : Ring.KrullDimLE 1 Rp := ⟨by
    change ringKrullDim Rp ≤ 1
    rw [hDim]⟩
  letI : Ring.DimensionLEOne Rp :=
    ⟨fun hp' hprime =>
      Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _ hp' hprime⟩
  letI : IsDedekindDomain Rp :=
    (isDedekindDomain_iff Rp (FractionRing Rp)).mpr
      ⟨inferInstance, inferInstance, inferInstance, fun h =>
        IsIntegrallyClosed.algebraMap_eq_of_integral h⟩
  have hnf := IsLocalization.AtPrime.not_isField R hp0 Rp
  exact ((IsDiscreteValuationRing.TFAE Rp hnf).out 0 2).mpr (inferInstance : IsDedekindDomain Rp)

/-- Every height-one localization of a Noetherian normal domain is a DVR. -/
theorem isDVR_at_height_one {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  let Rp := Localization.AtPrime p
  letI : IsIntegrallyClosed Rp :=
    isIntegrallyClosed_of_isLocalization Rp p.primeCompl p.primeCompl_le_nonZeroDivisors
  letI : IsNoetherianRing Rp := IsLocalization.isNoetherianRing p.primeCompl Rp inferInstance
  exact isDVR_at_height_one_of_local_properties p hp

/-- A squarefree element divisible by the generator of a height-one prime
is a uniformizer after localizing at that prime. -/
theorem irreducible_localize_squarefree_of_prime_dvd
    {R : Type*} [CommRing R] [IsDomain R] {q x : R} (hq : Prime q) (hsq : Squarefree x)
    (hdiv : q ∣ x) (P : Ideal R) [P.IsPrime] (hP : P = Ideal.span {q})
    [IsDiscreteValuationRing (Localization.AtPrime P)] :
    Irreducible (algebraMap R (Localization.AtPrime P) x) := by
  let L := Localization.AtPrime P
  let f := algebraMap R L
  obtain ⟨c, rfl⟩ := hdiv
  have hc : c ∈ P.primeCompl := by
    change c ∉ P
    rw [hP, Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    exact hq.not_unit (hsq q ⟨a, by rw [ha, mul_assoc]⟩)
  have hqL : Irreducible (f q) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    calc
      maximalIdeal L = P.map f := (Localization.AtPrime.map_eq_maximalIdeal (I := P)).symm
      _ = (Ideal.span {q}).map f := congrArg (Ideal.map f) hP
      _ = Ideal.span {f q} := by rw [Ideal.map_span, Set.image_singleton]
  let hunit := IsLocalization.map_units L (⟨c, hc⟩ : P.primeCompl)
  have ha : Associated (f q) (f (q * c)) := by
    refine ⟨hunit.unit, ?_⟩
    rw [hunit.unit_spec, map_mul]
  exact ha.irreducible hqL

/-- The local unramifiedness criterion for an extension of DVRs with separable
residue extension, expressed by its uniformizer exponent. -/
theorem formallyUnramified_iff_uniformizer_exponent_one
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    {π : R} {τ : S} {e : ℕ} (hπ : Irreducible π) (hτ : Irreducible τ)
    (he : Associated (algebraMap R S π) (τ ^ e)) :
    Algebra.FormallyUnramified R S ↔ e = 1 := by
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq,
    and_iff_right (inferInstance : Algebra.IsSeparable (ResidueField R) (ResidueField S))]
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer τ).mp hτ,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton]
  constructor
  · intro h
    apply uniformizer_exponent_eq_of_associated_powers hτ.ne_zero hτ.not_isUnit
    simpa only [pow_one] using he.symm.trans h
  · intro h
    simpa only [h, pow_one] using he

/-- In a DVR extension with separable residue field extension, unramifiedness is
equivalent to the upper normalized valuation of a lower uniformizer being one. -/
theorem formallyUnramified_iff_addVal_uniformizer_eq_one
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    {π : R} (hπ : Irreducible π) (hne : algebraMap R S π ≠ 0) :
    Algebra.FormallyUnramified R S ↔ IsDiscreteValuationRing.addVal S (algebraMap R S π) = 1 := by
  obtain ⟨τ, hτ⟩ := IsDiscreteValuationRing.exists_prime S
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hτ.irreducible
  have hv : IsDiscreteValuationRing.addVal S (algebraMap R S π) = e := by
    obtain ⟨u, hu⟩ := he.symm
    rw [← hu, mul_comm, IsDiscreteValuationRing.addVal_def' u hτ.irreducible]
  rw [formallyUnramified_iff_uniformizer_exponent_one hπ hτ.irreducible he, hv, ← Nat.cast_one (R := ℕ∞)]
  exact Nat.cast_inj.symm

/-- At a height-one pair of a finite-type extension of Noetherian normal
domains, the DVR ramification exponent detects unramifiedness at the upper
prime when the residue extension is separable. -/
theorem isUnramifiedAt_iff_height_one_exponent_one
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Algebra R S] [Algebra.EssFiniteType R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hp : p.height = 1) (hq : q.height = 1)
    [Algebra.IsSeparable p.ResidueField q.ResidueField]
    {π : Localization.AtPrime p} {τ : Localization.AtPrime q} {e : ℕ}
    (hπ : Irreducible π) (hτ : Irreducible τ)
    (he : Associated (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over π)
      (τ ^ e)) :
    Algebra.IsUnramifiedAt R q ↔ e = 1 := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let f := Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over
  letI : Algebra Rp Sq := f.toAlgebra
  letI : IsLocalHom (algebraMap Rp Sq) :=
    Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  letI : IsScalarTower R Rp Sq := IsScalarTower.of_algebraMap_eq fun x =>
    (Localization.localRingHom_to_map p q (algebraMap R S) Ideal.LiesOver.over x).symm
  letI : Algebra.EssFiniteType Rp Sq := .of_comp R _ _
  letI : IsDiscreteValuationRing Rp := isDVR_at_height_one p hp
  letI : IsDiscreteValuationRing Sq := isDVR_at_height_one q hq
  have hSep : Algebra.IsSeparable (ResidueField Rp) (ResidueField Sq) := by
    change Algebra.IsSeparable p.ResidueField q.ResidueField
    infer_instance
  have hEquiv : Algebra.IsUnramifiedAt R q ↔ Algebra.FormallyUnramified Rp Sq := by
    change Algebra.FormallyUnramified R Sq ↔ _
    exact ⟨fun _ => .of_comp R _ _, fun _ => .comp _ Rp _⟩
  exact hEquiv.trans (formallyUnramified_iff_uniformizer_exponent_one hπ hτ he)

end EValuesFactorization
