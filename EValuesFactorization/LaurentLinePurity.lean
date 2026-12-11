import EValuesFactorization.CurveCoefficientLocalization
import EValuesFactorization.EtaleLaurentVariable
import EValuesFactorization.EtaleNormalComponents
import EValuesFactorization.HeightOneEtaleBaseChange
import EValuesFactorization.IntegralDominantMap
import EValuesFactorization.KummerEtaleDescent
import EValuesFactorization.KummerEtaleOverRatAlgebra
import EValuesFactorization.LaurentScalarModelPurity
import EValuesFactorization.LaurentScalarQuotient
import EValuesFactorization.NormalDomainPidPurity
import EValuesFactorization.ProductFactorLocalization
import Mathlib.RingTheory.Etale.Pi

/-! Height-one purity for Laurent lines by a positive power base change. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

private theorem etale_laurent_generic_of_heightOneUnramified
    {R D : Type} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra (LaurentPolynomial R) D] [Module.Finite (LaurentPolynomial R) D]
    [CharZero (FractionRing R)]
    (hInj : Function.Injective (algebraMap (LaurentPolynomial R) D))
    (hUnram : heightOneRamificationPrimes (LaurentPolynomial R) D = ∅) :
    let K := FractionRing R
    let A := LaurentPolynomial R
    let P := LaurentPolynomial K
    letI : Algebra A P := laurentCoefficientAlgebra R K
    Algebra.Etale P (P ⊗[A] D) := by
  let K := FractionRing R
  let A := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra A P := laurentCoefficientAlgebra R K
  let T := P ⊗[A] D
  let M := Algebra.algebraMapSubmonoid A R⁰
  let N := Algebra.algebraMapSubmonoid D M
  letI : Algebra D T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization M P := laurentCoefficient_isLocalization
  letI : IsLocalization N T := baseChange_isLocalization M
  have hCoeff : Function.Injective (algebraMap R A) := Finsupp.single_injective (0 : ℤ)
  have hN : N ≤ D⁰ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have ha₀ : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun hz =>
      ha₀ (hCoeff ((hInj (hz.trans (map_zero (algebraMap A D)).symm)).trans
        (map_zero (algebraMap R A)).symm)))
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors (S := T) D hN
  letI : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization T N hN
  letI : Module.Flat A P := IsLocalization.flat P M
  letI : IsPrincipalIdealRing P := laurentPolynomial_isPrincipalIdealRing K
  letI : CharZero P := charZero_of_injective_ringHom (algebraMap K P).injective
  have hP : Function.Injective (algebraMap P T) :=
    Algebra.TensorProduct.includeLeft_injective (S := P) hInj
  exact heightOnePurityForFiniteNormalDomains_of_pid P T hP
    (heightOneRamificationPrimes_eq_empty_of_localization M hUnram)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem etale_laurent_factor_of_genericScalarQuotient
    {R D C : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra (LaurentPolynomial R) D] [Module.Finite (LaurentPolynomial R) D]
    [CommRing C] [Algebra (FractionRing R) C] [Module.Finite (FractionRing R) C]
    (hPurity : HeightOnePurityForFiniteNormalDomains R)
    (hInj : Function.Injective (algebraMap (LaurentPolynomial R) D))
    (hUnram : heightOneRamificationPrimes (LaurentPolynomial R) D = ∅)
    (hQuotient :
      let K := FractionRing R
      let A := LaurentPolynomial R
      let P := LaurentPolynomial K
      letI : Algebra A P := laurentCoefficientAlgebra R K
      ∃ f : (P ⊗[K] C) →ₐ[P] (P ⊗[A] D), Function.Surjective f) :
    Algebra.Etale (LaurentPolynomial R) D := by
  let K := FractionRing R
  let A := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra A P := laurentCoefficientAlgebra R K
  let T := P ⊗[A] D
  let M := Algebra.algebraMapSubmonoid A R⁰
  let N := Algebra.algebraMapSubmonoid D M
  letI : Algebra D T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization M P := laurentCoefficient_isLocalization
  letI : IsLocalization N T := baseChange_isLocalization M
  have hCoeff : Function.Injective (algebraMap R A) := Finsupp.single_injective (0 : ℤ)
  have hN : N ≤ D⁰ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have ha₀ : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun hz =>
      ha₀ (hCoeff ((hInj (hz.trans (map_zero (algebraMap A D)).symm)).trans
        (map_zero (algebraMap R A)).symm)))
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors (S := T) D hN
  letI : Module.Flat A P := IsLocalization.flat P M
  obtain ⟨f, hf⟩ := hQuotient
  have hP : Function.Injective (algebraMap P T) :=
    Algebra.TensorProduct.includeLeft_injective (S := P) hInj
  obtain ⟨F, _, hFinite, e⟩ :=
    exists_scalarModel_of_laurent_domain_quotient (K := K) (C := C) (D := T) f hf hP
  letI : Module.Finite K F := hFinite
  exact etale_laurent_of_genericScalarModel_of_purity_coefficients hPurity hInj hUnram e

set_option maxHeartbeats 1400000 in
private def laurentCoefficientGenericEquiv
    {R K B C : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing B] [Algebra (LaurentPolynomial R) B] [CommRing C] [Algebra K C]
    (e : let T := K ⊗[R] LaurentPolynomial R
      letI : Algebra (LaurentPolynomial R) T := Algebra.TensorProduct.rightAlgebra
      (T ⊗[K] C) ≃ₐ[T] (T ⊗[LaurentPolynomial R] B)) :
    letI : Algebra (LaurentPolynomial R) (LaurentPolynomial K) := laurentCoefficientAlgebra R K
    (LaurentPolynomial K ⊗[K] C) ≃ₐ[LaurentPolynomial K]
      (LaurentPolynomial K ⊗[LaurentPolynomial R] B) := by
  let U := LaurentPolynomial R
  let T := K ⊗[R] U
  let P := LaurentPolynomial K
  letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra U P := laurentCoefficientAlgebra R K
  let uU : T ≃ₐ[U] P := laurentScalarExtension (k := R) (E := K)
  let uK : T ≃ₐ[K] P := AlgEquiv.ofRingEquiv (f := uU.toRingEquiv) fun a => by
    change (laurentScalarExtension (k := R) (E := K)) (a ⊗ₜ[R] (1 : U)) = LaurentPolynomial.C a
    rw [laurentScalarExtension_tmul, map_one, one_mul]
  let s := Algebra.TensorProduct.congr uK (AlgEquiv.refl : C ≃ₐ[K] C)
  let t := Algebra.TensorProduct.congr uU (AlgEquiv.refl : B ≃ₐ[U] B)
  refine AlgEquiv.ofRingEquiv (f := (s.symm.toRingEquiv.trans e.toRingEquiv).trans t.toRingEquiv) ?_
  intro a
  obtain ⟨x, rfl⟩ := uU.surjective a
  have hs : s (algebraMap T (T ⊗[K] C) x) = algebraMap P (P ⊗[K] C) (uU x) := rfl
  have ht : t (algebraMap T (T ⊗[U] B) x) = algebraMap P (P ⊗[U] B) (uU x) := rfl
  change t (e (s.symm (algebraMap P (P ⊗[K] C) (uU x)))) =
    algebraMap P (P ⊗[U] B) (uU x)
  rw [← hs, s.symm_apply_apply, e.commutes, ht]

set_option maxHeartbeats 2000000 in
private theorem etale_laurent_quotient_of_genericScalarModel
    {R B C D : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Algebra ℚ R]
    [CommRing B] [Algebra (LaurentPolynomial R) B] [Module.Finite (LaurentPolynomial R) B]
    [CommRing C] [Algebra (FractionRing R) C] [Module.Finite (FractionRing R) C]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra (LaurentPolynomial R) D]
    (hPurity : HeightOnePurityForFiniteNormalDomains R)
    (a : B →ₐ[LaurentPolynomial R] D) (ha : Function.Surjective a)
    (hInj : Function.Injective (algebraMap (LaurentPolynomial R) D))
    (hUnram : heightOneRamificationPrimes (LaurentPolynomial R) D = ∅)
    (w :
      let K := FractionRing R
      let U := LaurentPolynomial R
      let P := LaurentPolynomial K
      letI : Algebra U P := laurentCoefficientAlgebra R K
      (P ⊗[K] C) ≃ₐ[P] (P ⊗[U] B)) :
    Algebra.Etale (LaurentPolynomial R) D := by
  let K := FractionRing R
  let U := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra U P := laurentCoefficientAlgebra R K
  letI : Module.Finite U D := Module.Finite.of_surjective a.toLinearMap ha
  let m : (P ⊗[U] B) →ₐ[P] (P ⊗[U] D) := Algebra.TensorProduct.map (AlgHom.id P P) a
  have hm : Function.Surjective m := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero m⟩
    | tmul p d =>
      obtain ⟨b, rfl⟩ := ha d
      exact ⟨p ⊗ₜ[U] b, rfl⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add m _ _⟩
  exact etale_laurent_factor_of_genericScalarQuotient (R := R) (D := D) (C := C)
    hPurity hInj hUnram ⟨m.comp w.toAlgHom, hm.comp w.surjective⟩

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem etale_laurent_product_of_genericScalarModel
    {R B C : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [CommRing B] [Algebra (LaurentPolynomial R) B]
    [Module.Finite (LaurentPolynomial R) B]
    [CommRing C] [Algebra (FractionRing R) C] [Module.Finite (FractionRing R) C]
    (hPurity : HeightOnePurityForFiniteNormalDomains R)
    {ι : Type} [Fintype ι] (V : ι → Type) [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
    [∀ i, IsIntegrallyClosed (V i)] [∀ i, Algebra (LaurentPolynomial R) (V i)]
    (eV : B ≃ₐ[LaurentPolynomial R] (∀ i, V i))
    (hInj : ∀ i, Function.Injective (algebraMap (LaurentPolynomial R) (V i)))
    (hUnram : heightOneRamificationPrimes (LaurentPolynomial R) B = ∅)
    (hModel :
      let K := FractionRing R
      let U := LaurentPolynomial R
      let T := K ⊗[R] U
      letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
      (T ⊗[K] C) ≃ₐ[T] (T ⊗[U] B)) :
    Algebra.Etale (LaurentPolynomial R) B := by
  let K := FractionRing R
  let U := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra U P := laurentCoefficientAlgebra R K
  let w : (P ⊗[K] C) ≃ₐ[P] (P ⊗[U] B) :=
    laurentCoefficientGenericEquiv (R := R) (K := K) (B := B) (C := C) hModel
  have hPi : heightOneRamificationPrimes U (∀ i, V i) = ∅ :=
    heightOneRamificationPrimes_eq_empty_of_equiv eV hUnram
  have hEtale (i : ι) : Algebra.Etale U (V i) := by
    let a : B →ₐ[U] V i := (Pi.evalAlgHom U V i).comp eV.toAlgHom
    have ha : Function.Surjective a := (Function.surjective_eval i).comp eV.surjective
    have hFactor : heightOneRamificationPrimes U (V i) = ∅ :=
      heightOneRamificationPrimes_eq_empty_of_pi_factor V hPi i
    exact etale_laurent_quotient_of_genericScalarModel (R := R) (C := C)
      hPurity a ha (hInj i) hFactor w
  letI : Algebra.FormallyEtale U (∀ i, V i) :=
    (Algebra.FormallyEtale.pi_iff V).mpr fun i => (hEtale i).formallyEtale
  letI : Algebra.FormallyEtale U B := Algebra.FormallyEtale.of_equiv eV.symm
  letI : IsNoetherianRing (Polynomial R) := Polynomial.isNoetherianRing
  letI : IsNoetherianRing U := IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : Polynomial R)) U inferInstance
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 175000 in
/-- Height-one purity for finite normal domain extensions is preserved by
adding an invertible variable. The positive power base change supplies
the coefficient models of the domain factors. -/
theorem HeightOnePurityForFiniteNormalDomains.laurentPolynomial
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [Countable (FractionRing R)] (hPurity : HeightOnePurityForFiniteNormalDomains R) :
    HeightOnePurityForFiniteNormalDomains (LaurentPolynomial R) := by
  intro D _ _ _ _ _ hInj hUnram
  let K := FractionRing R
  let A := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra A P := laurentCoefficientAlgebra R K
  letI : CharZero K := charZero_of_injective_ringHom
    ((algebraMap R K).comp (algebraMap ℚ R)).injective
  letI : IsNoetherianRing (Polynomial R) := Polynomial.isNoetherianRing
  letI : IsNoetherianRing A := IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : Polynomial R)) A inferInstance
  letI : IsNoetherianRing D := IsNoetherianRing.of_finite A D
  have hEtale := etale_laurent_generic_of_heightOneUnramified hInj hUnram
  obtain ⟨n, hn, C, ringC, algC, finiteC, _, ⟨e⟩⟩ :=
    finite_laurentVariable_genericFiber_of_genericEtale D hEtale
  letI : CommRing C := ringC
  letI : Algebra K C := algC
  letI : Module.Finite K C := finiteC
  let U := KummerExtension R n
  let B := U ⊗[A] D
  letI : IsDomain U := inferInstanceAs (IsDomain A)
  letI : Module.Finite A U := KummerExtension.finite R n hn
  letI : Module.Free A U := KummerExtension.free R n hn
  letI : Algebra.Etale A U := kummerEtale_of_ratAlgebra R hn
  letI : Algebra.IsIntegral A U := Algebra.IsIntegral.of_finite A U
  letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
  let bcommD : (D ⊗[A] U) ≃ₐ[D] B :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm A D U).toRingEquiv) fun _ => rfl
  letI : Module.Finite D B := Module.Finite.of_surjective bcommD.toLinearMap bcommD.surjective
  letI : Algebra.Etale D B := Algebra.Etale.of_equiv bcommD
  letI : IsScalarTower A D B := Algebra.TensorProduct.right_isScalarTower
  letI : Algebra U (D ⊗[A] U) := Algebra.TensorProduct.rightAlgebra
  let bcomm : (D ⊗[A] U) ≃ₐ[U] B :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm A D U).toRingEquiv) fun _ => rfl
  have hB : heightOneRamificationPrimes U B = ∅ :=
    heightOneRamificationPrimes_eq_empty_of_equiv bcomm
      (heightOneRamificationPrimes_eq_empty_of_finiteEtale_baseChange (A := U) hUnram)
  obtain ⟨ι, _, V, ringV, algV, hV, ⟨eV⟩⟩ := finiteEtale_exists_domainComponents (R := D) (S := B)
  letI : ∀ i, CommRing (V i) := ringV
  letI : ∀ i, Algebra D (V i) := algV
  letI (i : ι) : IsDomain (V i) := (hV i).1
  letI (i : ι) : Module.Finite D (V i) := (hV i).2.1
  letI (i : ι) : Algebra.Etale D (V i) := (hV i).2.2
  letI (i : ι) : IsIntegrallyClosed (V i) := finiteEtale_isIntegrallyClosed (R := D)
  let v (i : ι) : B →ₐ[D] V i := (Pi.evalAlgHom D V i).comp eV.toAlgHom
  letI (i : ι) : Algebra B (V i) := (v i).toRingHom.toAlgebra
  letI (i : ι) : Algebra U (V i) := ((v i).toRingHom.comp (algebraMap U B)).toAlgebra
  letI (i : ι) : IsScalarTower U B (V i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eU : B ≃ₐ[U] (∀ i, V i) := AlgEquiv.ofRingEquiv (f := eV.toRingEquiv) fun _ => rfl
  have hU (i : ι) : Function.Injective (algebraMap U (V i)) := by
    apply ringHom_injective_of_integral_of_base_injective (A := A) (algebraMap U (V i))
    have hMap : (algebraMap U (V i)).comp (algebraMap A U) =
        (algebraMap D (V i)).comp (algebraMap A D) := by
      apply RingHom.ext
      intro a
      change v i (algebraMap U B (algebraMap A U a)) = algebraMap D (V i) (algebraMap A D a)
      rw [← IsScalarTower.algebraMap_apply A U B, IsScalarTower.algebraMap_apply A D B]
      exact (v i).commutes _
    rw [hMap]
    exact (finiteEtale_domain_algebraMap_injective (R := D)).comp hInj
  letI : Algebra (LaurentPolynomial R) B := inferInstanceAs (Algebra U B)
  letI (i : ι) : Algebra (LaurentPolynomial R) (V i) := inferInstanceAs (Algebra U (V i))
  letI : Module.Finite (LaurentPolynomial R) B := inferInstanceAs (Module.Finite U B)
  letI : Algebra.Etale U B :=
    etale_laurent_product_of_genericScalarModel (R := R) (C := C) hPurity V eU hU hB e
  letI : Algebra.FinitePresentation A D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact etale_of_kummer_baseChange (R := R) (D := D) hn

end

end EValuesFactorization
