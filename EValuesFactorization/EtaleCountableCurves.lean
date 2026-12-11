import EValuesFactorization.EtaleDomainComponents
import EValuesFactorization.GenericFiberNormalization
import WideE.ConnectedAffineLineCover
import WideE.TensorLocalization
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Unramified.Field

/-! Classification of connected finite étale covers of the affine line and the one-dimensional
torus over countable algebraically closed fields of characteristic zero. -/

namespace EValuesFactorization

open WideE
open scoped TensorProduct

theorem algebraicClosure_countable (K : Type) [Field K] [Countable K] :
    Countable (AlgebraicClosure K) := by
  letI : Countable {x : AlgebraicClosure K // IsAlgebraic K x} :=
    (Algebraic.countable K (AlgebraicClosure K)).to_subtype
  let f (x : AlgebraicClosure K) : {x : AlgebraicClosure K // IsAlgebraic K x} :=
    ⟨x, Algebra.IsAlgebraic.isAlgebraic x⟩
  exact (show Function.Injective f from fun _ _ h => congrArg Subtype.val h).countable

theorem nonempty_ringHom_complex_of_countable
    (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hComplex : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have htCard := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    (Subtype.val : t → ℂ) ht (Cardinal.mk_le_aleph0 (α := ℚ)) hComplex
  have hCard : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← htCard]
    exact (Cardinal.mk_le_aleph0 (α := s)).trans hComplex.le
  obtain ⟨j⟩ := (Cardinal.le_def s t).mp hCard
  let x : s → ℂ := Subtype.val ∘ j
  have hx : AlgebraicIndependent ℚ x := ht.1.comp j j.injective
  let R := Algebra.adjoin ℚ (Set.range (Subtype.val : s → K))
  let f : R →ₐ[ℚ] ℂ := (MvPolynomial.aeval x).comp hs.1.aevalEquiv.symm.toAlgHom
  letI : Algebra R ℂ := f.toRingHom.toAlgebra
  letI : NoZeroSMulDivisors R ℂ := NoZeroSMulDivisors.iff_algebraMap_injective.mpr
    ((algebraicIndependent_iff_injective_aeval.mp hx).comp hs.1.aevalEquiv.symm.injective)
  letI : Algebra.IsAlgebraic R K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[R] ℂ).toRingHom⟩

theorem finiteLaurentCoverHasKummerMap_of_algebra
    (K E : Type) [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    (h : FiniteLaurentCoverHasKummerMap E) :
    FiniteLaurentCoverHasKummerMap K := by
  intro Q _ _ _ _ _
  let R := LaurentPolynomial K
  let L := LaurentPolynomial E
  letI := laurentCoefficientAlgebra K E
  let A := L ⊗[R] Q
  letI : Nontrivial A := laurentCoefficientTensor_nontrivial K E Q
  letI : Module.Finite L A := inferInstanceAs (Module.Finite L (L ⊗[R] Q))
  letI : Algebra.Etale L A := inferInstanceAs (Algebra.Etale L (L ⊗[R] Q))
  obtain ⟨q, hq, ⟨f⟩⟩ := h A
  exact ⟨q, hq, nonempty_kummerPoint_of_coefficientExtension q
    (restrictKummerPointCoefficients q f)⟩

theorem finiteLaurentCoverHasKummerMap_of_complexEmbedding
    (K : Type) [Field K] [IsAlgClosed K] (emb : K →+* ℂ) :
    FiniteLaurentCoverHasKummerMap K := by
  letI : Algebra K ℂ := emb.toAlgebra
  exact finiteLaurentCoverHasKummerMap_of_algebra K ℂ
    finiteLaurentCoverHasKummerMap_complex

theorem laurent_of_connected_of_complexEmbedding
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (emb : K →+* ℂ)
    (A : Type) [CommRing A] [ConnectedSpace (PrimeSpectrum A)]
    [Algebra (LaurentPolynomial K) A] [Module.Finite (LaurentPolynomial K) A]
    [Algebra.Etale (LaurentPolynomial K) A] :
    ∃ q : ℕ, 0 < q ∧ q = Module.finrank (LaurentPolynomial K) A ∧
      Nonempty (A ≃ₐ[LaurentPolynomial K] KummerExtension K q) := by
  let R := LaurentPolynomial K
  letI : IsDomain A := isDomain_of_connected_finiteEtaleLaurent (K := K) (A := A)
  letI : IsPrincipalIdealRing R := StrictEUnit.laurentPolynomial_isPrincipalIdealRing K
  letI : IsIntegrallyClosed A := isIntegrallyClosed_of_finite_unramified_pid R A
  letI : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  obtain ⟨q, hq, ⟨f⟩⟩ := finiteLaurentCoverHasKummerMap_of_complexEmbedding K emb A
  obtain ⟨d, hd, _, ⟨e⟩⟩ := exists_kummerEquiv_of_integral_kummerMap hq f
  refine ⟨d, hd, ?_, ⟨e⟩⟩
  rw [Module.finrank_eq_card_basis ((KummerExtension.basis K d hd).map e.symm.toLinearEquiv),
    Fintype.card_fin]

theorem laurent_of_connected_of_countable
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
    (A : Type) [CommRing A] [ConnectedSpace (PrimeSpectrum A)]
    [Algebra (LaurentPolynomial K) A] [Module.Finite (LaurentPolynomial K) A]
    [Algebra.Etale (LaurentPolynomial K) A] :
    ∃ q : ℕ, 0 < q ∧ q = Module.finrank (LaurentPolynomial K) A ∧
      Nonempty (A ≃ₐ[LaurentPolynomial K] KummerExtension K q) := by
  obtain ⟨emb⟩ := nonempty_ringHom_complex_of_countable K
  exact laurent_of_connected_of_complexEmbedding emb A

universe u

private theorem isIntegrallyClosedIn_of_localizationAway
    {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B]
    (a : A) (ha : a ≠ 0) [IsLocalization.Away a B] : IsIntegrallyClosedIn A B :=
  isIntegrallyClosedIn_of_localization_nonZeroDivisors (Submonoid.powers a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

private theorem affineLine_zeroFiber_isReduced {K A : Type u} [Field K] [CommRing A]
    [Algebra (Polynomial K) A] [Algebra.Etale (Polynomial K) A] :
    IsReduced (A ⧸ Ideal.span {algebraMap (Polynomial K) A Polynomial.X}) := by
  let R := Polynomial K
  let I : Ideal A := Ideal.span {algebraMap R A Polynomial.X}
  let B := A ⧸ I
  letI : Algebra K A := ((algebraMap R A).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : R →ₐ[K] B := IsScalarTower.toAlgHom K R B
  let e : R →ₐ[K] K := Polynomial.aeval (0 : K)
  have hf : f Polynomial.X = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he : (Algebra.ofId K B).comp e = f := by
    apply Polynomial.algHom_ext
    change algebraMap K B (Polynomial.aeval (0 : K) Polynomial.X) = f Polynomial.X
    rw [Polynomial.aeval_X, map_zero, hf]
  letI : Algebra R K := e.toRingHom.toAlgebra
  letI : IsScalarTower R K B := IsScalarTower.of_algebraMap_eq fun p => (DFunLike.congr_fun he p).symm
  letI : Algebra.FiniteType K B := Algebra.FiniteType.of_restrictScalars_finiteType R K B
  letI : Algebra.FormallyUnramified K B := Algebra.FormallyUnramified.of_comp R K B
  exact Algebra.FormallyUnramified.isReduced_of_field K B

private theorem affineLine_coordinate_not_isUnit {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra (Polynomial K) A] [Module.Finite (Polynomial K) A]
    (hInj : Function.Injective (algebraMap (Polynomial K) A)) :
    ¬ IsUnit (algebraMap (Polynomial K) A Polynomial.X) := by
  let R := Polynomial K
  let m := RingHom.ker (Polynomial.evalRingHom (0 : K))
  letI : m.IsPrime := RingHom.ker_isPrime _
  letI : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have hker : RingHom.ker (algebraMap R A) ≤ m := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hInj]
    exact bot_le
  obtain ⟨p, hp, hOver⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain m hker
  have hx : algebraMap R A Polynomial.X ∈ p := by
    change Polynomial.X ∈ Ideal.comap (algebraMap R A) p
    rw [hOver]
    simp [m]
  exact fun hu => hp.ne_top (Ideal.eq_top_of_isUnit_mem p hx hu)

private theorem exponent_eq_one_of_reduced_coordinateFiber
    {A : Type*} [CommRing A] [IsDomain A] {x u : A} {d : ℕ} (hd : 0 < d)
    (hx : x ≠ 0) (hnu : ¬ IsUnit x) [IsReduced (A ⧸ Ideal.span {x})] (hu : u ^ d = x) : d = 1 := by
  let I : Ideal A := Ideal.span {x}
  have hxI : x ∈ I := Ideal.subset_span (by simp)
  have hnil : IsNilpotent (Ideal.Quotient.mk I u) := by
    refine ⟨d, ?_⟩
    rw [← map_pow, hu]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hxI
  have huI : u ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (isNilpotent_iff_eq_zero.mp hnil)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp huI
  have hu0 : u ≠ 0 := fun he => hx (hu.symm.trans (he.symm ▸ zero_pow hd.ne'))
  by_contra hd1
  have hd' : 1 < d := by omega
  have hmul : u * (u ^ (d - 1) * v) = u * 1 := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_one_add_one hd.ne', hu, mul_one]
    exact hv.symm
  have hunit : IsUnit (u ^ (d - 1)) :=
    isUnit_of_dvd_unit ⟨v, (mul_left_cancel₀ hu0 hmul).symm⟩ isUnit_one
  exact hnu (hu ▸ ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt hd')).mp hunit).pow d)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A finite étale domain over the polynomial line over a countable algebraically closed field of characteristic zero
is the polynomial line itself, via its given structure map. -/
theorem affine_of_countable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
    (A : Type) [CommRing A] [IsDomain A]
    [Algebra (Polynomial K) A] [Module.Finite (Polynomial K) A]
    [Algebra.Etale (Polynomial K) A] :
    Function.Bijective (algebraMap (Polynomial K) A) := by
  let R := Polynomial K
  let L := LaurentPolynomial K
  let T := L ⊗[R] A
  let x := algebraMap R A Polynomial.X
  letI : Algebra K A := ((algebraMap R A).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : NoZeroSMulDivisors R A := noZeroSMulDivisors_of_finiteEtale (K := K)
  have hinj : Function.Injective (algebraMap R A) := FaithfulSMul.algebraMap_injective R A
  have hx : x ≠ 0 := (map_ne_zero_iff _ hinj).mpr Polynomial.X_ne_zero
  let i : A →ₐ[R] T := Algebra.TensorProduct.includeRight
  letI : Algebra A T := i.toRingHom.toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algHom i
  letI : IsLocalization.Away x T := baseChange_isLocalizationAway (S := A) (T := L) Polynomial.X
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  letI : IrreducibleSpace (PrimeSpectrum T) := PrimeSpectrum.irreducibleSpace
  letI : ConnectedSpace (PrimeSpectrum T) := IrreducibleSpace.connectedSpace _
  obtain ⟨d, hd, hRank, ⟨e⟩⟩ := laurent_of_connected_of_countable (K := K) T
  let w := e.symm (KummerExtension.power K d 1)
  have hxT : algebraMap A T x = algebraMap L T (LaurentPolynomial.T 1) := by
    rw [← IsScalarTower.algebraMap_apply R A T, IsScalarTower.algebraMap_apply R L T]
    change algebraMap L T (Polynomial.toLaurent (Polynomial.X : R)) = _
    rw [Polynomial.toLaurent_X]
  have hw : w ^ d = algebraMap A T x := by
    rw [hxT, show w = e.symm (KummerExtension.power K d 1) from rfl, ← map_pow,
      KummerExtension.coordinate_pow, ← KummerExtension.algebraMap_coordinate, e.symm.commutes]
  letI : IsIntegrallyClosed A := isIntegrallyClosed_of_finite_unramified_pid R A
  letI : IsIntegrallyClosedIn A T := isIntegrallyClosedIn_of_localizationAway x hx
  obtain ⟨u, hu⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hd
    (show IsIntegral A (w ^ d) by rw [hw]; exact isIntegral_algebraMap)
  have hu' : u ^ d = x := IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
    (by rw [map_pow, hu, hw])
  letI : IsReduced (A ⧸ Ideal.span {x}) := affineLine_zeroFiber_isReduced
  have hd1 : d = 1 := exponent_eq_one_of_reduced_coordinateFiber hd hx
    (affineLine_coordinate_not_isUnit hinj) hu'
  letI : Module.Free R A := Module.free_of_finite_type_torsion_free'
  have hRankChange : Module.finrank L T = Module.finrank R A := Module.finrank_baseChange
  have hTop : (⊥ : Subalgebra R A) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one
    (hRankChange.symm.trans (hRank.symm.trans hd1))
  exact ⟨hinj, fun a => Algebra.mem_bot.mp (hTop.symm ▸ Algebra.mem_top (x := a))⟩


/-- In particular every connected finite étale algebra over this line is trivial. -/
theorem affine_connected_of_countable {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Countable K] (A : Type) [CommRing A]
    [Algebra (Polynomial K) A] [Module.Finite (Polynomial K) A]
    [Algebra.Etale (Polynomial K) A] [ConnectedSpace (PrimeSpectrum A)] :
    Function.Bijective (algebraMap (Polynomial K) A) := by
  let R := Polynomial K
  letI : Algebra K A := ((algebraMap R A).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : NoZeroSMulDivisors R A := noZeroSMulDivisors_of_finiteEtale (K := K)
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  letI : IsDomain A := isDomain_of_connected_localDomains fun p =>
    localization_atPrime_isDomain_of_unramified_pid (R := R) p.asIdeal
  exact affine_of_countable A

/-- Every finite étale algebra over the affine line over a countable algebraically
closed field of characteristic zero is split, including the zero algebra. -/
theorem finiteEtale_affineLine_split_of_countable
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
    (A : Type) [CommRing A] [Algebra (Polynomial K) A] [Module.Finite (Polynomial K) A]
    [Algebra.Etale (Polynomial K) A] :
    ∃ (I : Type) (_ : Finite I), Nonempty (A ≃ₐ[Polynomial K] (I → Polynomial K)) := by
  let R := Polynomial K
  letI : Algebra K A := ((algebraMap R A).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : NoZeroSMulDivisors R A := noZeroSMulDivisors_of_finiteEtale (K := K)
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  have hLoc (p : PrimeSpectrum A) : IsDomain (Localization.AtPrime p.asIdeal) :=
    localization_atPrime_isDomain_of_unramified_pid (R := R) p.asIdeal
  let I := minimalPrimes A
  letI : Finite I := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  let e (i : I) : (A ⧸ (i : Ideal A)) ≃ₐ[R] R := by
    letI : (i : Ideal A).IsPrime := i.property.1.1
    have h := finiteEtale_minimalPrime_of_localDomains (R := R) hLoc i
    letI := h.1
    letI := h.2
    letI : ConnectedSpace (PrimeSpectrum (A ⧸ (i : Ideal A))) := IrreducibleSpace.connectedSpace _
    exact (AlgEquiv.ofBijective (Algebra.ofId R _) (affine_connected_of_countable _)).symm
  exact ⟨I, inferInstance, ⟨(algEquivPiMinimalPrimesOfLocalDomains hLoc).trans (AlgEquiv.piCongrRight e)⟩⟩

/-- Every finite étale algebra over the one-dimensional torus is a finite
product of positive-degree Kummer algebras. -/
theorem finiteEtale_laurent_components_of_countable
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
    (A : Type) [CommRing A] [Algebra (LaurentPolynomial K) A] [Module.Finite (LaurentPolynomial K) A]
    [Algebra.Etale (LaurentPolynomial K) A] :
    ∃ (I : Type) (_ : Finite I) (d : I → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (A ≃ₐ[LaurentPolynomial K] ((i : I) → KummerExtension K (d i))) := by
  let R := LaurentPolynomial K
  letI : Algebra K A := ((algebraMap R A).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Free R A := moduleFree_of_finiteEtaleLaurent (K := K) (A := A)
  letI : IsPrincipalIdealRing R := StrictEUnit.laurentPolynomial_isPrincipalIdealRing K
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  have hLoc (p : PrimeSpectrum A) : IsDomain (Localization.AtPrime p.asIdeal) :=
    localization_atPrime_isDomain_of_unramified_pid (R := R) p.asIdeal
  let I := minimalPrimes A
  letI : Finite I := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  have h (i : I) : ∃ d : ℕ, 0 < d ∧ Nonempty ((A ⧸ (i : Ideal A)) ≃ₐ[R] KummerExtension K d) := by
    letI : (i : Ideal A).IsPrime := i.property.1.1
    have h := finiteEtale_minimalPrime_of_localDomains (R := R) hLoc i
    letI := h.1
    letI := h.2
    letI : ConnectedSpace (PrimeSpectrum (A ⧸ (i : Ideal A))) := IrreducibleSpace.connectedSpace _
    obtain ⟨d, hd, _, he⟩ := laurent_of_connected_of_countable (K := K) (A ⧸ (i : Ideal A))
    exact ⟨d, hd, he⟩
  choose d hd he using h
  exact ⟨I, inferInstance, d, hd, ⟨(algEquivPiMinimalPrimesOfLocalDomains hLoc).trans
    (AlgEquiv.piCongrRight fun i => (he i).some)⟩⟩

end EValuesFactorization
