import EValuesFactorization.InfiniteKummerPairing

/-! Inclusion and restriction across divisible Kummer exponents. -/

noncomputable section

namespace EValuesFactorization

variable {K L J : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

section ExponentReduction

set_option maxHeartbeats 90000
set_option synthInstance.maxHeartbeats 9000

variable {m : ℕ} [NeZero m] (hmn : m ∣ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
  (a : J → Kˣ) (α β : J → Lˣ)
  (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
  (hβ : ∀ i, (β i : L) ^ m = algebraMap K L (a i : K))

include hmn hζ hα hβ in
private theorem lowerRadical_eq_scalar_mul_pow (i : J) :
    ∃ b : K, (β i : L) = algebraMap K L b * (α i : L) ^ (n / m) := by
  let d := n / m
  have hr : ((β i : L) / (α i : L) ^ d) ^ m = 1 := by
    rw [div_pow, ← pow_mul, show d * m = n from Nat.div_mul_cancel hmn, hα, hβ]
    exact div_self ((map_ne_zero (algebraMap K L)).mpr (a i).ne_zero)
  let η := rootsOfUnity.mkOfPowEq ((β i : L) / (α i : L) ^ d) hr
  have hζm : IsPrimitiveRoot (ζ ^ d) m :=
    hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm
  have hp : (primitiveRoots m K).Nonempty :=
    ⟨ζ ^ d, (mem_primitiveRoots (NeZero.pos m)).mpr hζm⟩
  let e := rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective hp
  refine ⟨((e.symm η : Kˣ) : K), ?_⟩
  have he := rootsOfUnityEquivOfPrimitiveRoots_symm_apply (algebraMap K L).injective hp η
  change algebraMap K L ((e.symm η : Kˣ) : K) = (β i : L) / (α i : L) ^ d at he
  rw [he, div_mul_cancel₀ _ (pow_ne_zero d (α i).ne_zero)]

include hmn hζ hα hβ in
/-- Power divisibility gives an inclusion of the actual radical fields, for arbitrary
choices of the roots of the fixed radicands. -/
theorem radicalFamilyField_le_of_dvd :
    finiteRadicalField (K := K) β ≤ finiteRadicalField (K := K) α := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨b, hb⟩ := lowerRadical_eq_scalar_mul_pow hmn hζ a α β hα hβ i
  change (β i : L) ∈ finiteRadicalField (K := K) α
  rw [hb]
  let F := finiteRadicalField (K := K) α
  have hm : (α i : L) ∈ F :=
    IntermediateField.subset_adjoin K (Set.range fun j => (α j : L)) (Set.mem_range_self i)
  exact F.mul_mem (F.algebraMap_mem b) (pow_mem hm (n / m))

/-- Restriction along the actual inclusion of lower- and higher-exponent fields. -/
def radicalFamilyRestrict [CharZero K] :
    (finiteRadicalField (K := K) α ≃ₐ[K] finiteRadicalField (K := K) α) →*
    (finiteRadicalField (K := K) β ≃ₐ[K] finiteRadicalField (K := K) β) := by
  let F := finiteRadicalField (K := K) α
  let E := finiteRadicalField (K := K) β
  let j := IntermediateField.inclusion (radicalFamilyField_le_of_dvd hmn hζ a α β hα hβ)
  letI : Algebra E F := j.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsGalois K E :=
    radicalFamily_isGalois (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm) a β hβ
  exact AlgEquiv.restrictNormalHom E

theorem radicalFamilyRestrict_commutes [CharZero K]
    (σ : finiteRadicalField (K := K) α ≃ₐ[K] finiteRadicalField (K := K) α)
    (x : finiteRadicalField (K := K) β) :
    let j := IntermediateField.inclusion (radicalFamilyField_le_of_dvd hmn hζ a α β hα hβ)
    j (radicalFamilyRestrict hmn hζ a α β hα hβ σ x) = σ (j x) := by
  let F := finiteRadicalField (K := K) α
  let E := finiteRadicalField (K := K) β
  let j := IntermediateField.inclusion (radicalFamilyField_le_of_dvd hmn hζ a α β hα hβ)
  letI : Algebra E F := j.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsGalois K E :=
    radicalFamily_isGalois (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm) a β hβ
  exact σ.restrictNormal_commutes E x

/-- Restricting an ambient automorphism in two steps agrees with restricting it
directly to the lower exponent stage. -/
theorem radicalFamilyRestrict_restrictNormal [CharZero K] (σ : L ≃ₐ[K] L) :
    let F := finiteRadicalField (K := K) α
    let E := finiteRadicalField (K := K) β
    letI : IsGalois K F := radicalFamily_isGalois hζ a α hα
    letI : IsGalois K E :=
      radicalFamily_isGalois (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm) a β hβ
    radicalFamilyRestrict hmn hζ a α β hα hβ (σ.restrictNormal F) = σ.restrictNormal E := by
  let F := finiteRadicalField (K := K) α
  let E := finiteRadicalField (K := K) β
  letI : IsGalois K F := radicalFamily_isGalois hζ a α hα
  letI : IsGalois K E :=
    radicalFamily_isGalois (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm) a β hβ
  let j := IntermediateField.inclusion (radicalFamilyField_le_of_dvd hmn hζ a α β hα hβ)
  change radicalFamilyRestrict hmn hζ a α β hα hβ (σ.restrictNormal F) = σ.restrictNormal E
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  change (radicalFamilyRestrict hmn hζ a α β hα hβ (σ.restrictNormal F) x : L) =
    (σ.restrictNormal E x : L)
  calc
    _ = (σ.restrictNormal F (j x) : L) := congrArg (fun y : F => (y : L))
      (radicalFamilyRestrict_commutes hmn hζ a α β hα hβ (σ.restrictNormal F) x)
    _ = σ (x : L) := σ.restrictNormal_commutes F (j x)
    _ = _ := (σ.restrictNormal_commutes E x).symm

set_option maxHeartbeats 26000 in
/-- Under the actual restriction map the Kummer coordinates reduce modulo the lower
exponent, even when the chosen lower roots differ from powers by roots of unity. -/
theorem adjoinRadicalFamilyContinuousEquiv_restrict [CharZero K]
    (hindn : ∀ s : Finset J, KummerPowerIndependent n (fun i : s => a i))
    (hindm : ∀ s : Finset J, KummerPowerIndependent m (fun i : s => a i))
    (σ : finiteRadicalField (K := K) α ≃ₐ[K] finiteRadicalField (K := K) α) (i : J) :
    (adjoinRadicalFamilyContinuousEquiv
      (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm) a β hβ hindm
      (radicalFamilyRestrict hmn hζ a α β hα hβ σ)).toAdd i =
    ZMod.castHom hmn (ZMod m) ((adjoinRadicalFamilyContinuousEquiv hζ a α hα hindn σ).toAdd i) := by
  let F := finiteRadicalField (K := K) α
  let E := finiteRadicalField (K := K) β
  let d := n / m
  have hζm : IsPrimitiveRoot (ζ ^ d) m :=
    hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm
  let ρ := algebraMap K L ζ
  let τ : E ≃ₐ[K] E := radicalFamilyRestrict hmn hζ a α β hα hβ σ
  let u := (adjoinRadicalFamilyContinuousEquiv hζm a β hβ hindm τ).toAdd i
  let v := (adjoinRadicalFamilyContinuousEquiv hζ a α hα hindn σ).toAdd i
  let j : E →ₐ[K] F :=
    IntermediateField.inclusion (radicalFamilyField_le_of_dvd hmn hζ a α β hα hβ)
  let x : E := (finiteRadicalUnit (K := K) β i).val
  let y : F := (finiteRadicalUnit (K := K) α i).val
  obtain ⟨b, hb⟩ := lowerRadical_eq_scalar_mul_pow hmn hζ a α β hα hβ i
  have hx : j x = algebraMap K F b * y ^ d := Subtype.ext hb
  have hτ' : (τ x : L) = (algebraMap K L (ζ ^ d)) ^ u.val * (β i : L) :=
    adjoinRadicalFamilyContinuousEquiv_apply hζm a β hβ hindm τ i
  have hτ : (τ x : L) = (ρ ^ d) ^ u.val * (β i : L) := by
    simpa only [map_pow] using hτ'
  have hσ : (σ y : L) = ρ ^ v.val * (α i : L) :=
    adjoinRadicalFamilyContinuousEquiv_apply hζ a α hα hindn σ i
  have hcomm : j (τ x) = σ (j x) :=
    radicalFamilyRestrict_commutes hmn hζ a α β hα hβ σ x
  have hcomp : (τ x : L) = algebraMap K L b * (σ y : L) ^ d := by
    have hh : σ (algebraMap K F b * y ^ d) = algebraMap K F b * (σ y) ^ d := by
      rw [map_mul, map_pow, σ.commutes]
    exact (congrArg (fun z : F => (z : L)) hcomm).trans
      ((congrArg (fun z : F => (σ z : L)) hx).trans (congrArg (fun z : F => (z : L)) hh))
  have hswap (t : L) (k l : ℕ) : (t ^ k) ^ l = (t ^ l) ^ k := by
    rw [← pow_mul, Nat.mul_comm k l, pow_mul]
  have heq : (ρ ^ d) ^ u.val = (ρ ^ d) ^ v.val := by
    apply mul_right_cancel₀ (β i).ne_zero
    calc
      _ = (τ x : L) := hτ.symm
      _ = algebraMap K L b * (σ y : L) ^ d := hcomp
      _ = algebraMap K L b * (ρ ^ v.val * (α i : L)) ^ d :=
        congrArg (fun z : L => algebraMap K L b * z ^ d) hσ
      _ = algebraMap K L b * ((ρ ^ d) ^ v.val * (α i : L) ^ d) := by
        rw [mul_pow, hswap ρ v.val d]
      _ = _ := by
        rw [hb]
        ac_rfl
  have hη : IsPrimitiveRoot (ρ ^ d) m := by
    simpa only [map_pow] using hζm.map_of_injective (algebraMap K L).injective
  have hfin : IsOfFinOrder (ρ ^ d) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, NeZero.pos m, hη.pow_eq_one⟩
  have hmod := hfin.pow_eq_pow_iff_modEq.mp heq
  rw [← hη.eq_orderOf] at hmod
  change u = ZMod.castHom hmn (ZMod m) v
  calc
    u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
    _ = (v.val : ZMod m) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    _ = ZMod.castHom hmn (ZMod m) (v.val : ZMod n) := (ZMod.cast_natCast hmn v.val).symm
    _ = _ := congrArg (ZMod.castHom hmn (ZMod m)) (ZMod.natCast_zmod_val v)


end ExponentReduction

end EValuesFactorization
