import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Height

/-! Going-down and preservation of local dimension for finite normalizations. -/

namespace EValuesFactorization

private theorem normalization_hasGoingDown_of_galois_overfield
    {R K L M : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Field L] [Field M]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra K M] [Algebra L M] [Algebra R M]
    [IsScalarTower R K M] [IsScalarTower R L M]
    [FiniteDimensional K M] [IsGalois K M] :
    Algebra.HasGoingDown R (integralClosure R L) := by
  let D := integralClosure R L
  let C := integralClosure R M
  let f : L →ₐ[R] M := IsScalarTower.toAlgHom R L M
  let ι : D →ₐ[R] C :=
    { toFun := fun x => ⟨f x, IsIntegral.map f x.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f (x : L) (y : L))
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f (x : L) (y : L))
      commutes' := fun x => Subtype.ext (f.commutes x) }
  letI : Algebra D C := ι.toRingHom.toAlgebra
  letI : IsScalarTower R D C := IsScalarTower.of_algHom ι
  letI : Algebra.IsIntegral D C := ⟨fun x => (IsIntegralClosure.isIntegral R M x).tower_top⟩
  letI : IsFractionRing C M := integralClosure.isFractionRing_of_finite_extension K M
  have hι : Function.Injective (algebraMap D C) := fun _ _ h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))
  have hRM : Function.Injective (algebraMap R M) := by
    rw [IsScalarTower.algebraMap_eq R K M]
    exact (RingHom.injective (algebraMap K M)).comp (IsFractionRing.injective R K)
  have hRC : Function.Injective (algebraMap R C) := fun _ _ h =>
    hRM (congrArg Subtype.val h)
  constructor
  intro p hp Q hQ hpQ
  let q := Q.under R
  obtain ⟨Q₁, hQ₁, hQover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) Q
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hι]; exact bot_le)
  letI : Q₁.LiesOver Q := ⟨hQover.symm⟩
  letI : Q₁.LiesOver q := Ideal.LiesOver.trans Q₁ Q q
  obtain ⟨P₀, hP₀, hPover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) p
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hRC]; exact bot_le)
  letI : P₀.LiesOver p := ⟨hPover.symm⟩
  obtain ⟨Q₀, hP₀Q₀, hQ₀, hQ₀over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime q P₀ (hPover ▸ hpQ.le)
  letI : Q₀.LiesOver q := ⟨hQ₀over.symm⟩
  letI : Finite (C ≃ₐ[R] C) := Finite.of_equiv (M ≃ₐ[K] M) (galRestrict R K M C).toEquiv
  letI : Algebra.IsInvariant R C (C ≃ₐ[R] C) := Algebra.isInvariant_of_isGalois' R K M C
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R C (C ≃ₐ[R] C)
    Q₀ Q₁ ((Ideal.over_def Q₀ q).symm.trans (Ideal.over_def Q₁ q))
  let P₁ := P₀.map σ
  letI : P₁.IsPrime := Ideal.map_isPrime_of_equiv σ (I := P₀)
  letI : P₁.LiesOver p := Ideal.map_equiv_liesOver P₀ p σ
  refine ⟨P₁.comap ι, ?_, P₁.comap_isPrime ι, Ideal.comap_liesOver P₁ p ι⟩
  have hle : P₁ ≤ Q₁ := hσ.symm ▸ Ideal.map_mono (f := σ.toRingEquiv.toRingHom) hP₀Q₀
  exact hQover ▸ Ideal.comap_mono (f := ι.toRingHom) hle

/-- The integral closure of a normal domain in a finite separable
extension has going-down. The Galois closure moves a lifted prime to the
prescribed prime before contraction. -/
theorem normalization_hasGoingDown
    {R K L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Algebra.HasGoingDown R (integralClosure R L) := by
  let Ω := AlgebraicClosure L
  letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  letI : SMul K Ω := (inferInstance : Algebra K Ω).toSMul
  letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  letI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let M := IntermediateField.normalClosure K L Ω
  have hSep : Algebra.IsSeparable K M := by
    change Algebra.IsSeparable K ↥(⨆ i : L →ₐ[K] Ω, i.fieldRange)
    letI h (i : L →ₐ[K] Ω) : Algebra.IsSeparable K i.fieldRange :=
      AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField i)
    infer_instance
  letI : IsGalois K M :=
    { to_isSeparable := hSep
      to_normal := inferInstance }
  letI : Algebra R M := ((algebraMap K M).comp (algebraMap R K)).toAlgebra
  letI : SMul R M := (inferInstance : Algebra R M).toSMul
  letI : IsScalarTower R K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R L M := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R K M, IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply K L M]
  exact normalization_hasGoingDown_of_galois_overfield (M := M) (K := K)

/-- Going-down lifts chains ending at a contracted prime to chains of the
same length ending at the specified upper prime. -/
theorem height_under_le_of_hasGoingDown {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S]
    (Q : Ideal S) [Q.IsPrime] : (Q.under R).height ≤ Q.height := by
  let g := PrimeSpectrum.comap (algebraMap R S)
  let Q' : PrimeSpectrum S := ⟨Q, inferInstance⟩
  rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  change Order.height (g Q') ≤ Order.height Q'
  have lift_length (s : LTSeries (PrimeSpectrum R)) :
      ∀ T : PrimeSpectrum S, s.last = g T → s.length ≤ Order.height T := by
    induction hn : s.length using Nat.strong_induction_on generalizing s with
    | h n ih =>
      intro T hLast
      rw [← hn]
      by_cases h0 : s.length = 0
      · simp [h0]
      have hStep := s.eraseLast_last_rel_last h0
      rw [hLast] at hStep
      obtain ⟨P, hPT, hP, hPover⟩ :=
        Ideal.exists_ideal_lt_liesOver_of_lt (q := T.asIdeal.under R) T.asIdeal
          (show s.eraseLast.last.asIdeal < T.asIdeal.under R from hStep)
      let P' : PrimeSpectrum S := ⟨P, hP⟩
      have hP' : s.eraseLast.last = g P' := PrimeSpectrum.ext hPover.over
      have hlt : s.eraseLast.length < n := by
        rw [RelSeries.eraseLast_length, ← hn]
        omega
      have hlen : s.eraseLast.length + 1 = s.length := by
        rw [RelSeries.eraseLast_length]
        omega
      calc
        (s.length : ℕ∞) = (s.eraseLast.length : ℕ∞) + 1 := by exact_mod_cast hlen.symm
        _ ≤ Order.height P' + 1 := add_le_add_right (ih _ hlt _ rfl P' hP') _
        _ ≤ Order.height T := Order.height_add_one_le (show P' < T from hPT)
  exact Order.height_le fun s hs => lift_length s Q' hs

/-- In an integral extension with going-down, the length of chains ending at
an upper prime is bounded in both directions by chains ending at its contraction. -/
theorem height_eq_of_integral_hasGoingDown {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [Algebra.HasGoingDown R S]
    (Q : Ideal S) [Q.IsPrime] : Q.height = (Q.under R).height := by
  refine le_antisymm ?_ (height_under_le_of_hasGoingDown Q)
  let g := PrimeSpectrum.comap (algebraMap R S)
  let Q' : PrimeSpectrum S := ⟨Q, inferInstance⟩
  rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  change Order.height Q' ≤ Order.height (g Q')
  apply Order.height_le_height_apply_of_strictMono g
  intro P T hPT
  obtain ⟨hle, x, hxT, hxP⟩ := SetLike.lt_iff_le_and_exists.mp
    (show P.asIdeal < T.asIdeal from hPT)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxT, hxP⟩
    (Algebra.IsIntegral.isIntegral (R := R) x)

/-- Every prime of a finite separable normalization has the same height as
its contraction to the normal base. -/
theorem normalization_height_eq
    {R K L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (Q : Ideal (integralClosure R L)) [Q.IsPrime] :
    Q.height = (Q.under R).height := by
  letI : Algebra.HasGoingDown R (integralClosure R L) := normalization_hasGoingDown (K := K)
  exact height_eq_of_integral_hasGoingDown Q

/-- The two local rings of a prime pair in the normalization have equal
Krull dimension, as required in the purity criterion. -/
theorem normalization_localDimension_eq
    {R K L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (Q : Ideal (integralClosure R L)) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q) =
      ringKrullDim (Localization.AtPrime (Q.under R)) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (Q.under R), normalization_height_eq (K := K)]

end EValuesFactorization
