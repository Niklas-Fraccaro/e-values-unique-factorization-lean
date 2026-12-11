import EValuesFactorization.HeightOneRamification
import Mathlib.RingTheory.RingHom.Finite

/-! Height-one local rings of a finite normal extension over a valuation ring. -/

namespace EValuesFactorization

noncomputable section

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

/-- An integral extension of domains with an injective scalar map preserves height one
above a lower height-one prime. -/
theorem height_one_of_liesOver_integral
    {R D : Type*} [CommRing R] [CommRing D] [IsDomain R] [IsDomain D]
    [Algebra R D] [Algebra.IsIntegral R D] (hinj : Function.Injective (algebraMap R D))
    (p : Ideal R) [p.IsPrime] (q : Ideal D) [q.IsPrime] [q.LiesOver p] (hp : p.height = 1) :
    q.height = 1 := by
  let f := algebraMap R D
  have hover : q.comap f = p := Ideal.LiesOver.over.symm
  have hp0 := ((height_eq_one_iff_minimal_nonzero p).mp hp).1
  have hbot : (⊥ : Ideal D).comap f = ⊥ := Ideal.comap_bot_of_injective f hinj
  letI : (⊥ : Ideal D).IsPrime := Ideal.bot_prime
  refine (height_eq_one_iff_minimal_nonzero q).mpr ⟨fun h => hp0 (hover.symm.trans (h ▸ hbot)), ?_⟩
  intro r hr hrq hr0
  letI : r.IsPrime := hr
  by_contra hne
  have hrlt : (⊥ : Ideal D) < r := bot_lt_iff_ne_bot.mpr hr0
  obtain ⟨x, hxr, hx0⟩ := SetLike.exists_of_lt hrlt
  have hr0' : r.comap f ≠ ⊥ := ne_of_gt <| hbot ▸
    Ideal.comap_lt_comap_of_integral_mem_sdiff bot_le ⟨hxr, hx0⟩
      (Algebra.IsIntegral.isIntegral (R := R) x)
  obtain ⟨x, hxq, hxr⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hrq hne)
  have hlt : r.comap f < q.comap f :=
    Ideal.comap_lt_comap_of_integral_mem_sdiff hrq ⟨hxq, hxr⟩
      (Algebra.IsIntegral.isIntegral (R := R) x)
  rw [hover] at hlt
  exact hlt.ne (((height_eq_one_iff_minimal_nonzero p).mp hp).2 _ inferInstance hlt.le hr0')

/-- At a prime over a height-one DVR of the base, a finite normal extension also has a DVR.
The base and the extension only need Noetherianity after localization. -/
theorem isDVR_of_finite_normal_liesOver
    {R D : Type*} [CommRing R] [CommRing D] [IsDomain R] [IsDomain D]
    [Algebra R D] [Module.Finite R D] [IsIntegrallyClosed D]
    (hinj : Function.Injective (algebraMap R D)) (p : Ideal R) [p.IsPrime]
    (q : Ideal D) [q.IsPrime] [q.LiesOver p] [IsDiscreteValuationRing (Localization.AtPrime p)]
    (hp : p.height = 1) : IsDiscreteValuationRing (Localization.AtPrime q) := by
  let Rp := Localization.AtPrime p
  let M := Algebra.algebraMapSubmonoid D p.primeCompl
  let Dp := Localization M
  let Dq := Localization.AtPrime q
  have hover : p = q.comap (algebraMap R D) := Ideal.LiesOver.over
  have hM : M ≤ q.primeCompl := by
    rintro _ ⟨r, hr, rfl⟩
    exact fun h => hr (show r ∈ p from hover.symm ▸ h)
  let f : Rp →+* Dp := IsLocalization.map (S := Rp) (T := M) Dp
    (algebraMap R D) (Submonoid.le_comap_map p.primeCompl)
  letI : Algebra R Dp := ((algebraMap D Dp).comp (algebraMap R D)).toAlgebra
  letI : IsScalarTower R D Dp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Rp Dp := f.toAlgebra
  letI : IsScalarTower R Rp Dp := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.map_eq (S := Rp) (T := M) (Q := Dp) (g := algebraMap R D)
      (Submonoid.le_comap_map p.primeCompl) r).symm
  letI : Module.Finite Rp Dp := Module.Finite_of_isLocalization R D Rp Dp p.primeCompl
  letI : IsNoetherianRing Dp := IsNoetherianRing.of_finite Rp Dp
  letI : Algebra Dp Dq := IsLocalization.localizationAlgebraOfSubmonoidLe Dp Dq M q.primeCompl hM
  letI : IsScalarTower D Dp Dq :=
    IsLocalization.localization_isScalarTower_of_submonoid_le Dp Dq M q.primeCompl hM
  letI : IsLocalization (q.primeCompl.map (algebraMap D Dp)) Dq :=
    IsLocalization.isLocalization_of_submonoid_le Dp Dq M q.primeCompl hM
  letI : IsNoetherianRing Dq :=
    IsLocalization.isNoetherianRing (q.primeCompl.map (algebraMap D Dp)) Dq inferInstance
  letI : IsIntegrallyClosed Dq :=
    isIntegrallyClosed_of_isLocalization Dq q.primeCompl q.primeCompl_le_nonZeroDivisors
  exact isDVR_at_height_one_of_local_properties q (height_one_of_liesOver_integral hinj p q hp)

theorem normalization_algebraMap_injective
    {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    : Function.Injective (algebraMap R (integralClosure R L)) := by
  intro a b he
  have hab : algebraMap R L a = algebraMap R L b := congrArg Subtype.val he
  rw [IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K L] at hab
  exact IsFractionRing.injective R K ((algebraMap K L).injective hab)

/-- In a finite normalization, every upper prime over a height-one DVR gives a DVR of
the extension field, using its original embeddings. -/
theorem normalization_isDVR_liesOver
    {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Module.Finite R (integralClosure R L)]
    (p : Ideal R) [p.IsPrime] (q : Ideal (integralClosure R L)) [q.IsPrime] [q.LiesOver p]
    [IsDiscreteValuationRing (Localization.AtPrime p)] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime q) := by
  let D := integralClosure R L
  letI : IsIntegrallyClosed D := integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact isDVR_of_finite_normal_liesOver (normalization_algebraMap_injective (K := K)) p q hp

end

end EValuesFactorization
