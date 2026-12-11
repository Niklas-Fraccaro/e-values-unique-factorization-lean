import EValuesFactorization.FiniteValuationInertiaTower
import EValuesFactorization.ValuationComapLocal
import EValuesFactorization.ValuationInertiaOverDVR

/-! Inertia restriction for arbitrary prolongations of a discrete valuation. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- The center of a prolongation in the finite normalization contracts to
the maximal ideal of the original valuation ring. -/
theorem normalizationCenter_liesOver_maximalIdeal
    {R K L : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K)
    (hR : ∀ a : R, algebraMap R L a ∈ W) :
    ((maximalIdeal W).comap (normalizationInclusionOfValuation W hR)).LiesOver (maximalIdeal R) := by
  let j := normalizationInclusionOfValuation W hR
  let ρ := fromProlongedValuation W hW
  have hComm : j.comp (algebraMap R (integralClosure R L)) = ρ := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    rw [RingHom.comp_apply, normalizationInclusionOfValuation_apply]
    exact IsScalarTower.algebraMap_apply R K L a
  have hl := isLocalHom_fromProlongedValuation W hW
  have hMax : (maximalIdeal W).comap ρ = maximalIdeal R :=
    ((IsLocalRing.local_hom_TFAE ρ).out 0 4).mp hl
  refine ⟨?_⟩
  change maximalIdeal R = ((maximalIdeal W).comap j).comap (algebraMap R (integralClosure R L))
  rw [Ideal.comap_comap, hComm, hMax]

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- In a finite Galois tower over a DVR in residue characteristic zero,
the inertia of any prolongation surjects onto the inertia of its restriction. -/
theorem map_valuationInertia_restrict_eq_of_dvrProlongation
    {R K L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L] [CharZero (ResidueField R)]
    (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional K F] [FiniteDimensional F L] [IsGalois K F] [IsGalois F L]
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K F,
      ← IsScalarTower.algebraMap_apply K F L]
  let U := W.comap (algebraMap F L)
  have hU : U.comap (algebraMap K F) = valuationSubringOfFractionRing R K := by
    change (W.comap (algebraMap F L)).comap (algebraMap K F) = valuationSubringOfFractionRing R K
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K F L, hW]
  let B := integralClosure R F
  let C := integralClosure R L
  letI : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension K F
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : IsDedekindDomain B := integralClosure.isDedekindDomain R K F
  letI : IsDedekindDomain C := integralClosure.isDedekindDomain R K L
  letI : Module.Finite R B := IsIntegralClosure.finite R K F B
  letI : Module.Finite R C := IsIntegralClosure.finite R K L C
  let t : B →ₐ[R] L := IsScalarTower.toAlgHom R F L |>.comp (IsScalarTower.toAlgHom R B F)
  let f : B →ₐ[R] C := t.codRestrict C fun b =>
    IsIntegral.map (R := R) (IsScalarTower.toAlgHom K F L) b.property
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : Algebra B L := t.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algHom f
  letI : IsScalarTower R B L := IsScalarTower.of_algHom t
  letI : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsIntegralClosure C B L := by
    refine ⟨Subtype.val_injective, fun {x} => ?_⟩
    exact ⟨fun hx => ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩,
      fun ⟨c, hc⟩ => hc ▸ c.property.tower_top⟩
  letI : Module.Finite B C := IsIntegralClosure.finite B F L C
  have hR (a : R) : algebraMap R L a ∈ W := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (fromProlongedValuation W hW a).property
  have hS (a : R) : algebraMap R F a ∈ U := by
    rw [IsScalarTower.algebraMap_apply R K F]
    exact (fromProlongedValuation U hU a).property
  let j := normalizationInclusionOfValuation W hR
  let i := normalizationInclusionOfValuation U hS
  letI : Algebra C W := j.toAlgebra
  letI : Algebra B U := i.toAlgebra
  have hj : W.toSubring.subtype.comp j = algebraMap C L :=
    RingHom.ext (normalizationInclusionOfValuation_apply W hR)
  have hi : U.toSubring.subtype.comp i = algebraMap B F :=
    RingHom.ext (normalizationInclusionOfValuation_apply U hS)
  letI : IsScalarTower C W L := IsScalarTower.of_algebraMap_eq fun c => (RingHom.congr_fun hj c).symm
  letI : IsScalarTower B U F := IsScalarTower.of_algebraMap_eq fun b => (RingHom.congr_fun hi b).symm
  let p := maximalIdeal R
  let q := (maximalIdeal U).comap i
  let Q := (maximalIdeal W).comap j
  letI : q.IsPrime := (maximalIdeal U).comap_isPrime i
  letI : Q.IsPrime := (maximalIdeal W).comap_isPrime j
  letI : q.LiesOver p := normalizationCenter_liesOver_maximalIdeal U hU hS
  letI : Q.LiesOver p := normalizationCenter_liesOver_maximalIdeal W hW hR
  have hComm : j.comp f.toRingHom = (valuationComapHom W (algebraMap F L)).comp i := by
    apply RingHom.ext
    intro b
    apply Subtype.ext
    change (j (f b) : L) = algebraMap F L (i b : F)
    rw [normalizationInclusionOfValuation_apply, normalizationInclusionOfValuation_apply]
    rfl
  letI : Q.LiesOver q := valuationCenter_liesOver_of_comap W (algebraMap F L) f.toRingHom i j hComm
  letI : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q
    ((Ideal.over_def q p) ▸ (inferInstance : p.IsMaximal))
  letI : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q
    ((Ideal.over_def Q p) ▸ (inferInstance : p.IsMaximal))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp : p ≠ ⊥ := by
    change maximalIdeal R ≠ ⊥
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact fun h => hπ.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hq : q ≠ ⊥ := fun h =>
    hp ((Ideal.over_def q p).trans (h ▸ Ideal.comap_bot_of_injective _
      (normalization_algebraMap_injective (K := K))))
  have hQ : Q ≠ ⊥ := fun h =>
    hp ((Ideal.over_def Q p).trans (h ▸ Ideal.comap_bot_of_injective _
      (normalization_algebraMap_injective (K := K))))
  letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq _
  letI : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ _
  letI : IsLocalization q.primeCompl U := valuationSubring_isLocalization_atCenter U i hi
  letI : IsLocalization Q.primeCompl W := valuationSubring_isLocalization_atCenter W j hj
  letI : CharZero (R ⧸ p) := inferInstanceAs (CharZero (ResidueField R))
  exact map_valuationInertia_restrict_eq_of_primeTower_of_tower F p hp q Q W rfl rfl

set_option maxHeartbeats 1300000 in
/-- Absolute inertia at any prolongation of a DVR surjects onto inertia in
every finite Galois intermediate field. -/
theorem map_valuationInertia_restrict_eq_of_dvrProlongation_absolute
    {R K L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [IsGalois K L] [CharZero (ResidueField R)]
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = valuationSubringOfFractionRing R K)
    (F : FiniteGaloisIntermediateField K L) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  apply map_valuationInertia_restrict_eq_of_finiteSurjectivity W _ F
  intro D E hDE
  letI : Algebra D E := (Subsemiring.inclusion hDE).toAlgebra
  letI : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower D E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsGalois D E := IsGalois.tower_top_of_isGalois K D E
  letI : FiniteDimensional D E := FiniteDimensional.right K D E
  have hE : (W.comap (algebraMap E L)).comap (algebraMap K E) =
      valuationSubringOfFractionRing R K := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K E L, hW]
  have hD : (W.comap (algebraMap E L)).comap (algebraMap D E) = W.comap (algebraMap D L) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq D E L]
  change (valuationInertia (K := K) (W.comap (algebraMap E L))).map
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) D) = _
  rw [← hD]
  exact map_valuationInertia_restrict_eq_of_dvrProlongation D _ hE

end

end EValuesFactorization
