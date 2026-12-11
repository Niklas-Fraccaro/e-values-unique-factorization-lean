import EValuesFactorization.IntegralClosureChart
import EValuesFactorization.HeightOneFiniteExtension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Localization.AtPrime

/-! Valuation subrings, their centers, and the corresponding embedded localizations. -/

namespace EValuesFactorization

noncomputable section

/-- The valuation subring defined by a valuation ring in its own fraction field. -/
def valuationSubringOfFractionRing (R K : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] : ValuationSubring K :=
  ValuationSubring.ofSubring (algebraMap R K).range (ValuationRing.isInteger_or_isInteger (R := R))

/-- A local map of a valuation ring into a subring of its fraction field
identifies that subring with the image of the valuation ring. -/
theorem valuationSubring_eq_of_localHom
    {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : ValuationSubring K) (j : R →+* W) [IsLocalHom j]
    (hj : W.toSubring.subtype.comp j = algebraMap R K) :
    W = valuationSubringOfFractionRing R K := by
  have hMap (r : R) : (j r : K) = algebraMap R K r := RingHom.congr_fun hj r
  refine le_antisymm ?_ (fun _ ⟨r, hr⟩ => ?_)
  swap
  · rw [← hr, ← hMap]
    exact (j r).property
  intro x hx
  change ∃ r : R, algebraMap R K r = x
  obtain ⟨r, hr⟩ | ⟨r, hr⟩ := ValuationRing.isInteger_or_isInteger R x
  · exact ⟨r, hr⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, (map_zero _).trans hx0.symm⟩
    have hu : IsUnit (j r) := isUnit_of_mul_eq_one _ (⟨x, hx⟩ : W) (Subtype.ext (by
      change (j r : K) * x = 1
      rw [hMap, hr, inv_mul_cancel₀ hx0]))
    obtain ⟨u, rfl⟩ := IsUnit.of_map j r hu
    refine ⟨(↑u⁻¹ : R), ?_⟩
    have he : algebraMap R K (↑u⁻¹ : R) * x⁻¹ = 1 := by
      rw [← hr, ← map_mul, Units.inv_mul, map_one]
    exact (eq_inv_of_mul_eq_one_left he).trans (inv_inv x)

/-- A local map of valuation rings identifies the smaller ring with the
restriction of the larger one to the smaller fraction field. -/
theorem comap_valuationSubringOfFractionRing_of_localHom
    {A B K L : Type*} [CommRing A] [IsDomain A] [ValuationRing A] [CommRing B] [IsDomain B]
    [ValuationRing B] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L] (j : A →+* B) [IsLocalHom j]
    (hj : (algebraMap B L).comp j = (algebraMap K L).comp (algebraMap A K)) :
    (valuationSubringOfFractionRing B L).comap (algebraMap K L) = valuationSubringOfFractionRing A K := by
  let W := (valuationSubringOfFractionRing B L).comap (algebraMap K L)
  let ρ := (algebraMap A K).codRestrict W.toSubring fun a => by
    change (algebraMap K L) (algebraMap A K a) ∈ (algebraMap B L).range
    exact ⟨j a, RingHom.congr_fun hj a⟩
  let jB := (algebraMap B L).codRestrict (algebraMap B L).range fun b => ⟨b, rfl⟩
  let e := RingEquiv.ofBijective jB ⟨
    fun _ _ h => IsFractionRing.injective B L (congrArg Subtype.val h),
    fun ⟨_, ⟨b, hb⟩⟩ => ⟨b, Subtype.ext hb⟩⟩
  let τ : W →+* B := e.symm.toRingHom.comp
    (((algebraMap K L).comp W.toSubring.subtype).codRestrict (algebraMap B L).range fun w => w.property)
  have hτ (a : A) : τ (ρ a) = j a := by
    apply (IsFractionRing.injective B L)
    have h := e.apply_symm_apply ⟨algebraMap K L (algebraMap A K a), (ρ a).property⟩
    exact (congrArg Subtype.val h).trans (RingHom.congr_fun hj a).symm
  letI : IsLocalHom ρ := ⟨fun a ha => IsUnit.of_map j a (by
    rw [← hτ a]
    exact ha.map τ)⟩
  exact valuationSubring_eq_of_localHom W ρ (RingHom.ext fun _ => rfl)

/-- The algebra of the common fraction field over the localization at a prime. -/
def fractionFieldAlgebraAtPrime
    {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (q : Ideal D) [q.IsPrime] : Algebra (Localization.AtPrime q) K :=
  (IsLocalization.lift (M := q.primeCompl) (g := algebraMap D K) fun s =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
      (nonZeroDivisors.ne_zero (q.primeCompl_le_nonZeroDivisors s.property)))).toAlgebra

set_option maxHeartbeats 850000 in
/-- If the localization at the center is a valuation ring, the original
valuation subring is exactly its image in the common field. -/
theorem valuationSubring_eq_centerLocalization
    {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (W : ValuationSubring K) (j : D →+* W) (hj : W.toSubring.subtype.comp j = algebraMap D K) :
    let m := IsLocalRing.maximalIdeal W
    let q := m.comap j
    letI : q.IsPrime := m.comap_isPrime j
    let Q := Localization.AtPrime q
    letI : Algebra Q K := fractionFieldAlgebraAtPrime q
    letI : IsScalarTower D Q K := IsScalarTower.of_algebraMap_eq fun d =>
      (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
    letI : IsFractionRing Q K :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl Q K
    ∀ [ValuationRing Q], W = valuationSubringOfFractionRing Q K := by
  let m := IsLocalRing.maximalIdeal W
  let q := m.comap j
  letI : q.IsPrime := m.comap_isPrime j
  let Q := Localization.AtPrime q
  letI : Algebra Q K := fractionFieldAlgebraAtPrime q
  letI : IsScalarTower D Q K := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
  letI : IsFractionRing Q K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl Q K
  change ∀ [ValuationRing Q], W = valuationSubringOfFractionRing Q K
  intro hV
  letI : ValuationRing Q := hV
  let e : W ≃ₐ[W] Localization.AtPrime m :=
    IsLocalization.atUnits (S := Localization.AtPrime m) W m.primeCompl fun w hw =>
      show IsUnit w from not_not.mp fun hnu => hw ((IsLocalRing.mem_maximalIdeal w).mpr hnu)
  let f := Localization.localRingHom q m j rfl
  let g : Q →+* W := e.symm.toRingHom.comp f
  letI : IsLocalHom f := Localization.isLocalHom_localRingHom q m j rfl
  letI : IsLocalHom e.symm.toRingHom :=
    isLocalHom_of_leftInverse e.toRingHom (fun x => e.apply_symm_apply x)
  letI : IsLocalHom g := ⟨fun x hx => IsUnit.of_map f x (IsUnit.of_map e.symm.toRingHom (f x) hx)⟩
  apply valuationSubring_eq_of_localHom W g
  apply IsLocalization.ringHom_ext q.primeCompl
  apply RingHom.ext
  intro d
  change ((e.symm (f (algebraMap D Q d))) : K) = algebraMap Q K (algebraMap D Q d)
  rw [Localization.localRingHom_to_map, e.symm.commutes]
  rw [← IsScalarTower.algebraMap_apply D Q K]
  exact RingHom.congr_fun hj d

private theorem valuationSubring_isIntegrallyClosed {L : Type*} [Field L] (W : ValuationSubring L) :
    IsIntegrallyClosed W :=
  (show W.valuation.Integers W from ⟨Subtype.coe_injective, fun w =>
    (W.valuation_le_one_iff w).mpr w.property, fun x hx => ⟨⟨x, (W.valuation_le_one_iff x).mp hx⟩, rfl⟩⟩).integrallyClosed

/-- An integral closure maps into any valuation subring of the same field
which contains the original ring. -/
def normalizationInclusionOfValuation
    {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (W : ValuationSubring L) (hW : ∀ a : A, algebraMap A L a ∈ W) :
    integralClosure A L →+* W := by
  let j := (algebraMap A L).codRestrict W.toSubring hW
  letI : Algebra A W := j.toAlgebra
  letI : IsScalarTower A W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsIntegrallyClosed W := valuationSubring_isIntegrallyClosed W
  exact (integralClosureToChart (A := A) (U := W) (L := L)).toRingHom

theorem normalizationInclusionOfValuation_apply
    {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (W : ValuationSubring L) (hW : ∀ a : A, algebraMap A L a ∈ W) (x : integralClosure A L) :
    (normalizationInclusionOfValuation W hW x : L) = (x : L) := by
  let j := (algebraMap A L).codRestrict W.toSubring hW
  letI : Algebra A W := j.toAlgebra
  letI : IsScalarTower A W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsIntegrallyClosed W := valuationSubring_isIntegrallyClosed W
  exact algebraMap_integralClosureToChart (U := W) x

/-- A center above a localization contracts to its defining prime when the
map from the lower local ring is local. -/
theorem center_liesOver_of_localHom_atPrime
    {A D L : Type*} [CommRing A] [CommRing D] [Algebra A D] [Field L]
    (p : Ideal A) [p.IsPrime] (W : ValuationSubring L) (j : D →+* W)
    (j₀ : Localization.AtPrime p →+* W) [IsLocalHom j₀]
    (hj : j.comp (algebraMap A D) = j₀.comp (algebraMap A (Localization.AtPrime p))) :
    ((IsLocalRing.maximalIdeal W).comap j).LiesOver p := by
  constructor
  ext a
  change a ∈ p ↔ (j.comp (algebraMap A D)) a ∈ IsLocalRing.maximalIdeal W
  rw [hj]
  change a ∈ p ↔ j₀ (algebraMap A (Localization.AtPrime p) a) ∈ IsLocalRing.maximalIdeal W
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p]
  exact not_not.symm

/-- The map to a valuation subring that prolongs the original valuation. -/
def fromProlongedValuation
    {R K L : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K) : R →+* W :=
  ((algebraMap K L).comp (algebraMap R K)).codRestrict W.toSubring fun r => by
    change algebraMap R K r ∈ W.comap (algebraMap K L)
    rw [hW]
    exact ⟨r, rfl⟩

/-- Prolongation permits no new units among the original elements. -/
theorem isLocalHom_fromProlongedValuation
    {R K L : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K) :
    IsLocalHom (fromProlongedValuation W hW) := by
  refine ⟨fun a ha => ?_⟩
  have ha₀ : algebraMap R K a ≠ 0 := by
    intro h
    apply ha.ne_zero
    apply Subtype.ext
    change algebraMap K L (algebraMap R K a) = (0 : L)
    rw [h, map_zero]
  obtain ⟨u, hu⟩ := ha
  have hu' : ((u : W) : L) = algebraMap K L (algebraMap R K a) := congrArg Subtype.val hu
  have hInv : ((↑(u⁻¹) : W) : L) = (algebraMap K L (algebraMap R K a))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hu']
    exact congrArg Subtype.val (Units.inv_mul u)
  have hm : (algebraMap R K a)⁻¹ ∈ W.comap (algebraMap K L) := by
    change algebraMap K L (algebraMap R K a)⁻¹ ∈ W
    rw [map_inv₀, ← hInv]
    exact (↑(u⁻¹) : W).property
  rw [hW] at hm
  obtain ⟨b, hb⟩ := hm
  exact isUnit_of_mul_eq_one a b ((IsFractionRing.injective R K) (by
    rw [map_mul, hb, mul_inv_cancel₀ ha₀, map_one]))

set_option maxHeartbeats 850000 in
/-- A valuation ring integral over the original valuation ring represents the
unique prolongation in its fraction field. -/
theorem valuationProlongation_iff_of_integral
    {R B K L : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing B] [IsDomain B] [ValuationRing B] [Algebra R B] [Algebra.IsIntegral R B]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [Algebra B L] [IsFractionRing B L] [Algebra R L] [IsScalarTower R B L]
    [IsScalarTower R K L] (W : ValuationSubring L) :
    W.comap (algebraMap K L) = valuationSubringOfFractionRing R K ↔
      W = valuationSubringOfFractionRing B L := by
  have hTower : (algebraMap B L).comp (algebraMap R B) =
      (algebraMap K L).comp (algebraMap R K) := by
    rw [← IsScalarTower.algebraMap_eq R B L, ← IsScalarTower.algebraMap_eq R K L]
  constructor
  · intro hW
    let ρ := fromProlongedValuation W hW
    letI : IsLocalHom ρ := isLocalHom_fromProlongedValuation W hW
    have hR (a : R) : algebraMap R L a ∈ W := by
      rw [IsScalarTower.algebraMap_apply R K L]
      exact (ρ a).property
    let j : B →+* W := (algebraMap B L).codRestrict W.toSubring fun b => by
      let x : integralClosure R L := ⟨algebraMap B L b,
        (Algebra.IsIntegral.isIntegral (R := R) b).map (IsScalarTower.toAlgHom R B L)⟩
      change (x : L) ∈ W
      rw [← normalizationInclusionOfValuation_apply W hR x]
      exact (normalizationInclusionOfValuation W hR x).property
    have hj : j.comp (algebraMap R B) = ρ := by
      apply RingHom.ext
      intro a
      exact Subtype.ext (RingHom.congr_fun hTower a)
    let q := (IsLocalRing.maximalIdeal W).comap j
    letI : q.IsPrime := Ideal.IsPrime.comap j
    have hq : q.comap (algebraMap R B) = IsLocalRing.maximalIdeal R := by
      change ((IsLocalRing.maximalIdeal W).comap j).comap (algebraMap R B) = IsLocalRing.maximalIdeal R
      rw [Ideal.comap_comap, hj]
      exact ((IsLocalRing.local_hom_TFAE ρ).out 0 4).mp (inferInstance : IsLocalHom ρ)
    have hMax : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q (by
      rw [hq]
      infer_instance)
    letI : IsLocalHom j := ((IsLocalRing.local_hom_TFAE j).out 4 0).mp (IsLocalRing.eq_maximalIdeal hMax)
    exact valuationSubring_eq_of_localHom W j (RingHom.ext fun _ => rfl)
  · rintro rfl
    have hMax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (IsLocalRing.maximalIdeal B)
    letI : IsLocalHom (algebraMap R B) := ((IsLocalRing.local_hom_TFAE (algebraMap R B)).out 4 0).mp
      (IsLocalRing.eq_maximalIdeal hMax)
    exact comap_valuationSubringOfFractionRing_of_localHom (algebraMap R B) hTower

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Every prolongation of a height-one DVR to a finite extension is the
embedded localization of the finite normalization at its center. -/
theorem valuationProlongation_eq_localizedNormalization
    {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra (FractionRing A) L]
    [Algebra A L] [IsScalarTower A (FractionRing A) L] [FiniteDimensional (FractionRing A) L]
    [Module.Finite A (integralClosure A L)] (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    [IsDiscreteValuationRing (Localization.AtPrime p)] (W : ValuationSubring L)
    (hW : W.comap (algebraMap (FractionRing A) L) =
      valuationSubringOfFractionRing (Localization.AtPrime p) (FractionRing A)) :
    letI : IsFractionRing (integralClosure A L) L :=
      integralClosure.isFractionRing_of_finite_extension (A := A) (FractionRing A) L
    ∃ (q : Ideal (integralClosure A L)) (_ : q.IsPrime), q.LiesOver p ∧
      letI : Algebra (Localization.AtPrime q) L := fractionFieldAlgebraAtPrime q
      (W : Set L) = Set.range (algebraMap (Localization.AtPrime q) L) := by
  let D := integralClosure A L
  let K := FractionRing A
  let R := Localization.AtPrime p
  let ρ := fromProlongedValuation W hW
  letI : IsLocalHom ρ := isLocalHom_fromProlongedValuation W hW
  have hρ (a : A) : (ρ (algebraMap A R a) : L) = algebraMap A L a := by
    change algebraMap K L (algebraMap R K (algebraMap A R a)) = algebraMap A L a
    rw [← IsScalarTower.algebraMap_apply A R K, ← IsScalarTower.algebraMap_apply A K L]
  have hA (a : A) : algebraMap A L a ∈ W := hρ a ▸ (ρ (algebraMap A R a)).property
  let j := normalizationInclusionOfValuation W hA
  let q : Ideal D := (IsLocalRing.maximalIdeal W).comap j
  letI : q.IsPrime := (IsLocalRing.maximalIdeal W).comap_isPrime j
  have hLies : q.LiesOver p := center_liesOver_of_localHom_atPrime p W j ρ <| RingHom.ext fun a => by
    apply Subtype.ext
    exact (normalizationInclusionOfValuation_apply W hA (algebraMap A D a)).trans (hρ a).symm
  letI : q.LiesOver p := hLies
  letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    normalization_isDVR_liesOver (K := K) p q hp
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension (A := A) K L
  have hj : W.toSubring.subtype.comp j = algebraMap D L :=
    RingHom.ext (normalizationInclusionOfValuation_apply W hA)
  letI : Algebra (Localization.AtPrime q) L := fractionFieldAlgebraAtPrime q
  letI : IsScalarTower D (Localization.AtPrime q) L := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
  letI : IsFractionRing (Localization.AtPrime q) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl (Localization.AtPrime q) L
  have he : W = valuationSubringOfFractionRing (Localization.AtPrime q) L :=
    valuationSubring_eq_centerLocalization W j hj
  refine ⟨q, inferInstance, hLies, ?_⟩
  exact congrArg (fun V : ValuationSubring L => (V : Set L)) he

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The valuation of each localized prime of a finite normalization prolongs
the valuation at its height-one contraction. -/
theorem localizedNormalization_valuationProlongs
    {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra (FractionRing A) L]
    [Algebra A L] [IsScalarTower A (FractionRing A) L] [FiniteDimensional (FractionRing A) L]
    [Module.Finite A (integralClosure A L)] (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    [IsDiscreteValuationRing (Localization.AtPrime p)] (q : Ideal (integralClosure A L))
    [q.IsPrime] [q.LiesOver p] :
    letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
      normalization_isDVR_liesOver (K := FractionRing A) p q hp
    letI : IsFractionRing (integralClosure A L) L :=
      integralClosure.isFractionRing_of_finite_extension (A := A) (FractionRing A) L
    letI : Algebra (Localization.AtPrime q) L := fractionFieldAlgebraAtPrime q
    letI : IsScalarTower (integralClosure A L) (Localization.AtPrime q) L :=
      IsScalarTower.of_algebraMap_eq fun d => (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
    letI : IsFractionRing (Localization.AtPrime q) L :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl (Localization.AtPrime q) L
    (valuationSubringOfFractionRing (Localization.AtPrime q) L).comap (algebraMap (FractionRing A) L) =
      valuationSubringOfFractionRing (Localization.AtPrime p) (FractionRing A) := by
  let D := integralClosure A L
  let K := FractionRing A
  let R := Localization.AtPrime p
  let Q := Localization.AtPrime q
  letI : IsDiscreteValuationRing Q := normalization_isDVR_liesOver (K := K) p q hp
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension (A := A) K L
  letI : Algebra Q L := fractionFieldAlgebraAtPrime q
  letI : IsScalarTower D Q L := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
  letI : IsFractionRing Q L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl Q L
  let j : R →+* Q := Localization.localRingHom p q (algebraMap A D) Ideal.LiesOver.over
  letI : IsLocalHom j := Localization.isLocalHom_localRingHom p q (algebraMap A D) Ideal.LiesOver.over
  apply comap_valuationSubringOfFractionRing_of_localHom j
  apply IsLocalization.ringHom_ext p.primeCompl
  apply RingHom.ext
  intro a
  change algebraMap Q L (j (algebraMap A R a)) = algebraMap K L (algebraMap R K (algebraMap A R a))
  rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply D Q L,
    ← IsScalarTower.algebraMap_apply A D L, ← IsScalarTower.algebraMap_apply A R K,
    ← IsScalarTower.algebraMap_apply A K L]

end

end EValuesFactorization
