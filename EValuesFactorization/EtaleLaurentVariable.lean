import EValuesFactorization.EtaleLaurentScalarModel
import EValuesFactorization.EtaleIntegralClosure

/-! Generic comparison after a power base change in one Laurent variable. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct nonZeroDivisors

local instance (priority := 100) laurentVariableRightAlgebra
    {R S A : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A] :
    Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 1950000 in
set_option synthInstance.maxHeartbeats 175000 in
/-- A finite Laurent algebra that is étale at the generic point of the
coefficient ring becomes a coefficient algebra there after a positive
power base change. -/
theorem finite_laurentVariable_genericFiber_of_genericEtale
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D]
    (hEtale :
      let K := FractionRing R
      let A := LaurentPolynomial R
      let P := LaurentPolynomial K
      letI : Algebra A P := laurentCoefficientAlgebra R K
      Algebra.Etale P (P ⊗[A] D)) :
    let K := FractionRing R
    let A := LaurentPolynomial R
    ∃ (n : ℕ) (_ : 0 < n) (C : Type) (_ : CommRing C) (_ : Algebra K C),
      let U := KummerExtension R n
      let T := K ⊗[R] U
      letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
      Module.Finite K C ∧ Algebra.Etale K C ∧
        Nonempty (T ⊗[K] C ≃ₐ[T] T ⊗[U] (U ⊗[A] D)) := by
  let K := FractionRing R
  let A := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra A P := laurentCoefficientAlgebra R K
  let D' := P ⊗[A] D
  letI : Algebra.Etale P D' := hEtale
  obtain ⟨n, hn, C, hC, hKC, hFin, hEt, ⟨s⟩⟩ :=
    finiteEtale_laurent_scalarModel_by_power_of_countable (k := K) D'
  letI : CommRing C := hC
  letI : Algebra K C := hKC
  let U := KummerExtension R n
  let T := K ⊗[R] U
  letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
  let V := KummerExtension K n
  let B := U ⊗[A] D
  letI : Algebra U V := kummerScalarExtensionAlgebra n
  letI : Algebra A V := ((algebraMap P V).comp (algebraMap A P)).toAlgebra
  letI : Algebra A T := ((algebraMap U T).comp (algebraMap A U)).toAlgebra
  letI : IsScalarTower A U T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A U V := kummerScalarExtensionAlgebra_tower n
  letI : IsScalarTower A P V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A A V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u := kummerScalarExtensionEquiv (k := R) (E := K) n
  let uK := kummerScalarExtensionEquivOverCoefficients (k := R) (E := K) n
  let uA : T ≃ₐ[A] V := AlgEquiv.ofRingEquiv (f := u.toRingEquiv) fun a => by
    rw [IsScalarTower.algebraMap_apply A U T, IsScalarTower.algebraMap_apply A U V]
    exact u.commutes _
  let e₀ : T ⊗[U] B ≃ₐ[T] T ⊗[A] D := Algebra.TensorProduct.cancelBaseChange A U T T D
  let e₁ : T ⊗[A] D ≃ₐ[A] V ⊗[A] D :=
    Algebra.TensorProduct.congr uA (AlgEquiv.refl : D ≃ₐ[A] D)
  let e₂ : V ⊗[A] D ≃ₐ[V] V ⊗[P] D' := (Algebra.TensorProduct.cancelBaseChange A P V V D).symm
  let t := (e₀.toRingEquiv.trans e₁.toRingEquiv).trans e₂.toRingEquiv
  let d : T ⊗[K] C ≃ₐ[K] V ⊗[K] C := Algebra.TensorProduct.congr uK (AlgEquiv.refl : C ≃ₐ[K] C)
  let e := (d.toRingEquiv.trans s.toRingEquiv).trans t.symm
  refine ⟨n, hn, C, hC, hKC, hFin, hEt, ⟨AlgEquiv.ofRingEquiv (f := e) fun a => ?_⟩⟩
  apply t.injective
  change t (t.symm (s (d (algebraMap T (T ⊗[K] C) a)))) = t (algebraMap T (T ⊗[U] B) a)
  rw [t.apply_symm_apply]
  have hd : d (algebraMap T (T ⊗[K] C) a) = algebraMap V (V ⊗[K] C) (u a) := by
    change d (a ⊗ₜ[K] (1 : C)) = u a ⊗ₜ[K] (1 : C)
    rfl
  rw [hd, s.commutes]
  change _ = e₂ (e₁ (e₀ (algebraMap T (T ⊗[U] B) a)))
  rw [e₀.commutes]
  change _ = e₂ (e₁ (a ⊗ₜ[A] (1 : D)))
  rw [show e₁ (a ⊗ₜ[A] (1 : D)) = u a ⊗ₜ[A] (1 : D) by
    change Algebra.TensorProduct.congr uA (AlgEquiv.refl : D ≃ₐ[A] D) (a ⊗ₜ[A] (1 : D)) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rfl]
  exact (Algebra.TensorProduct.cancelBaseChange_symm_tmul A P V V D (u a) (1 : D)).symm

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A finite étale algebra with one Laurent variable becomes a coefficient
algebra at the generic point of its coefficient ring after a positive
power base change. -/
theorem finiteEtale_laurentVariable_genericFiber
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] [Algebra.Etale (LaurentPolynomial R) D] :
    let K := FractionRing R
    let A := LaurentPolynomial R
    ∃ (n : ℕ) (_ : 0 < n) (C : Type) (_ : CommRing C) (_ : Algebra K C),
      let U := KummerExtension R n
      let T := K ⊗[R] U
      letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
      Module.Finite K C ∧ Algebra.Etale K C ∧
        Nonempty (T ⊗[K] C ≃ₐ[T] T ⊗[U] (U ⊗[A] D)) := by
  letI : Algebra (LaurentPolynomial R) (LaurentPolynomial (FractionRing R)) :=
    laurentCoefficientAlgebra R (FractionRing R)
  exact finite_laurentVariable_genericFiber_of_genericEtale D inferInstance

set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- The generic scalar algebra can be taken to be the base change of the
fiber at one in the new Kummer coordinate. -/
theorem finiteEtale_laurentVariable_genericFiberFromEvaluation
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] [Algebra.Etale (LaurentPolynomial R) D] :
    ∃ (n : ℕ) (_ : 0 < n),
      let U := KummerExtension R n
      letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
      let B := U ⊗[LaurentPolynomial R] D
      letI : CommRing B := Algebra.TensorProduct.instCommRing
      letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
      let C := R ⊗[U] B
      letI : CommRing C := Algebra.TensorProduct.instCommRing
      letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
      let T := FractionRing R ⊗[R] U
      letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
      Nonempty (T ⊗[U] (U ⊗[R] C) ≃ₐ[T] T ⊗[U] B) := by
  let K := FractionRing R
  let A := LaurentPolynomial R
  obtain ⟨n, hn, H, hH, hKH, _, _, ⟨e⟩⟩ := finiteEtale_laurentVariable_genericFiber (R := R) D
  letI : CommRing H := hH
  letI : Algebra K H := hKH
  let U := KummerExtension R n
  let r := kummerAugmentation R n
  letI : Algebra U R := r.toRingHom.toAlgebra
  let B := U ⊗[A] D
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
  letI : Algebra R B := ((algebraMap U B).comp (algebraMap R U)).toAlgebra
  letI : IsScalarTower R U B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := R ⊗[U] B
  letI : CommRing C := Algebra.TensorProduct.instCommRing
  letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
  let T := K ⊗[R] U
  letI : CommRing T := Algebra.TensorProduct.instCommRing
  letI : Algebra K T := Algebra.TensorProduct.leftAlgebra
  letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
  let ρ := tensorAugmentation (L := K) r
  letI : Algebra T K := ρ.toRingHom.toAlgebra
  letI : IsScalarTower K T K := IsScalarTower.of_algebraMap_eq fun a => by
    change a = ρ (a ⊗ₜ[R] (1 : U))
    rw [tensorAugmentation_tmul, map_one, map_one, one_mul]
  let J := T ⊗[K] H
  let J' := T ⊗[U] B
  let C' := K ⊗[R] C
  letI : CommRing J := Algebra.TensorProduct.instCommRing
  letI : CommRing J' := Algebra.TensorProduct.instCommRing
  letI : CommRing C' := Algebra.TensorProduct.instCommRing
  letI : Algebra T J := Algebra.TensorProduct.leftAlgebra
  letI : Algebra T J' := Algebra.TensorProduct.leftAlgebra
  letI : Algebra K C' := Algebra.TensorProduct.leftAlgebra
  let d : K ⊗[T] J ≃ₐ[K] H :=
    (Algebra.TensorProduct.cancelBaseChange K T K K H).trans (Algebra.TensorProduct.lid K H)
  let e' : K ⊗[T] J ≃ₐ[K] K ⊗[T] J' :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e
  let f : H ≃ₐ[K] C' := (d.symm.trans e').trans (tensorBaseChangeFiberEquiv (L := K) (A := U) (D := B) r)
  let g : T ⊗[K] C' ≃ₐ[T] J' :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) f.symm).trans e
  exact ⟨n, hn, ⟨(tensorBaseChangeScalarEquiv (A := U) (L := K) C).trans g⟩⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- The Kummer pullback and the extension of its fiber at one agree if both
are the integral models of their generic fibers. -/
theorem finiteEtale_laurentVariable_scalarModel_of_normalGenericFiber
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] [Algebra.Etale (LaurentPolynomial R) D] :
    ∃ (n : ℕ) (_ : 0 < n),
      let U := KummerExtension R n
      letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
      let B := U ⊗[LaurentPolynomial R] D
      letI : CommRing B := Algebra.TensorProduct.instCommRing
      letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
      let C := R ⊗[U] B
      letI : CommRing C := Algebra.TensorProduct.instCommRing
      letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
      let S := U ⊗[R] C
      letI : CommRing S := Algebra.TensorProduct.instCommRing
      letI : Algebra U S := Algebra.TensorProduct.leftAlgebra
      let T := FractionRing R ⊗[R] U
      letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
      letI : Algebra S (T ⊗[U] S) := Algebra.TensorProduct.rightAlgebra
      letI : Algebra B (T ⊗[U] B) := Algebra.TensorProduct.rightAlgebra
      IsIntegralClosure S U (T ⊗[U] S) → IsIntegralClosure B U (T ⊗[U] B) → Nonempty (S ≃ₐ[U] B) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := finiteEtale_laurentVariable_genericFiberFromEvaluation (R := R) D
  let U := KummerExtension R n
  letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
  let B := U ⊗[LaurentPolynomial R] D
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
  let C := R ⊗[U] B
  letI : CommRing C := Algebra.TensorProduct.instCommRing
  letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
  let S := U ⊗[R] C
  letI : CommRing S := Algebra.TensorProduct.instCommRing
  letI : Algebra U S := Algebra.TensorProduct.leftAlgebra
  let T := FractionRing R ⊗[R] U
  letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra S (T ⊗[U] S) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra B (T ⊗[U] B) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower U S (T ⊗[U] S) := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower U B (T ⊗[U] B) := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower U T (T ⊗[U] S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower U T (T ⊗[U] B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨n, hn, ?_⟩
  change IsIntegralClosure S U (T ⊗[U] S) → IsIntegralClosure B U (T ⊗[U] B) → Nonempty (S ≃ₐ[U] B)
  intro hS hB
  letI := hS
  letI := hB
  exact ⟨normalizationEquivOfGenericFiber (R := U) (B := S) (D := B)
    (C := T ⊗[U] S) (S := T ⊗[U] B) (e.restrictScalars U)⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Kummer pullback comes from its evaluation fiber when the two finite
models are normal and nonzero coefficients act by non-zero-divisors on both. -/
theorem finiteEtale_laurentVariable_scalarModel_of_integrallyClosed
    {R : Type} [CommRing R] [IsDomain R] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] [Algebra.Etale (LaurentPolynomial R) D] :
    ∃ (n : ℕ) (_ : 0 < n),
      let U := KummerExtension R n
      letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
      let B := U ⊗[LaurentPolynomial R] D
      letI : CommRing B := Algebra.TensorProduct.instCommRing
      letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
      let C := R ⊗[U] B
      letI : CommRing C := Algebra.TensorProduct.instCommRing
      letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
      let S := U ⊗[R] C
      letI : CommRing S := Algebra.TensorProduct.instCommRing
      letI : Algebra U S := Algebra.TensorProduct.leftAlgebra
      let M := Algebra.algebraMapSubmonoid U R⁰
      ∀ [IsIntegrallyClosed S] [IsIntegrallyClosed B],
        Algebra.algebraMapSubmonoid S M ≤ S⁰ → Algebra.algebraMapSubmonoid B M ≤ B⁰ →
          Nonempty (S ≃ₐ[U] B) := by
  obtain ⟨n, hn, h⟩ := finiteEtale_laurentVariable_scalarModel_of_normalGenericFiber (R := R) D
  let U := KummerExtension R n
  letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
  let B := U ⊗[LaurentPolynomial R] D
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
  let C := R ⊗[U] B
  letI : CommRing C := Algebra.TensorProduct.instCommRing
  letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
  let S := U ⊗[R] C
  letI : CommRing S := Algebra.TensorProduct.instCommRing
  letI : Algebra U S := Algebra.TensorProduct.leftAlgebra
  let M := Algebra.algebraMapSubmonoid U R⁰
  let T := FractionRing R ⊗[R] U
  letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization M T := baseChange_isLocalization (B := U) (T := FractionRing R) R⁰
  letI : Algebra S (T ⊗[U] S) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra B (T ⊗[U] B) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower U S (T ⊗[U] S) := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower U B (T ⊗[U] B) := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (Algebra.algebraMapSubmonoid S M) (T ⊗[U] S) := baseChange_isLocalization M
  letI : IsLocalization (Algebra.algebraMapSubmonoid B M) (T ⊗[U] B) := baseChange_isLocalization M
  letI : Module.Finite U B := inferInstanceAs (Module.Finite U (U ⊗[LaurentPolynomial R] D))
  letI : Module.Finite R C := inferInstanceAs (Module.Finite R (R ⊗[U] B))
  letI : Module.Finite U S := inferInstanceAs (Module.Finite U (U ⊗[R] C))
  letI : Algebra.IsIntegral U B := Algebra.IsIntegral.of_finite U B
  letI : Algebra.IsIntegral U S := Algebra.IsIntegral.of_finite U S
  refine ⟨n, hn, ?_⟩
  change ∀ [IsIntegrallyClosed S] [IsIntegrallyClosed B], Algebra.algebraMapSubmonoid S M ≤ S⁰ →
    Algebra.algebraMapSubmonoid B M ≤ B⁰ → Nonempty (S ≃ₐ[U] B)
  intro hS hB hMS hMB
  letI : IsIntegrallyClosed S := hS
  letI : IsIntegrallyClosed B := hB
  letI : IsIntegrallyClosedIn S (T ⊗[U] S) := isIntegrallyClosedIn_of_localization_nonZeroDivisors _ hMS
  letI : IsIntegrallyClosedIn B (T ⊗[U] B) := isIntegrallyClosedIn_of_localization_nonZeroDivisors _ hMB
  exact h IsIntegralClosure.of_isIntegrallyClosedIn IsIntegralClosure.of_isIntegrallyClosedIn

set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- Over a normal noetherian Laurent base, a positive power pullback of a
finite étale algebra comes from the fiber of the pullback at one. -/
theorem finiteEtale_laurentVariable_scalarModel
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed (Polynomial R)] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] [Algebra.Etale (LaurentPolynomial R) D] :
    ∃ (n : ℕ) (_ : 0 < n),
      let U := KummerExtension R n
      letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
      let B := U ⊗[LaurentPolynomial R] D
      letI : CommRing B := Algebra.TensorProduct.instCommRing
      letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
      Nonempty (U ⊗[R] (R ⊗[U] B) ≃ₐ[U] B) := by
  obtain ⟨n, hn, h⟩ := finiteEtale_laurentVariable_scalarModel_of_normalGenericFiber (R := R) D
  let U := KummerExtension R n
  letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
  let B := U ⊗[LaurentPolynomial R] D
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
  let C := R ⊗[U] B
  letI : CommRing C := Algebra.TensorProduct.instCommRing
  letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
  let S := U ⊗[R] C
  letI : CommRing S := Algebra.TensorProduct.instCommRing
  letI : Algebra U S := Algebra.TensorProduct.leftAlgebra
  letI : Module.Finite U B := inferInstanceAs (Module.Finite U (U ⊗[LaurentPolynomial R] D))
  letI : Module.Finite U S := inferInstanceAs (Module.Finite U (U ⊗[R] C))
  letI : Algebra.Etale U B := inferInstanceAs (Algebra.Etale U (U ⊗[LaurentPolynomial R] D))
  letI : Algebra.Etale U S := inferInstanceAs (Algebra.Etale U (U ⊗[R] C))
  letI : IsDomain U := inferInstanceAs (IsDomain (LaurentPolynomial R))
  letI : IsNoetherianRing U := IsLocalization.isNoetherianRing
    (S := LaurentPolynomial R) (Submonoid.powers (Polynomial.X : Polynomial R)) inferInstance
  letI : IsIntegrallyClosed U := isIntegrallyClosed_of_isLocalization (LaurentPolynomial R)
    (Submonoid.powers (Polynomial.X : Polynomial R))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  let M := Algebra.algebraMapSubmonoid U R⁰
  let T := FractionRing R ⊗[R] U
  letI : Algebra U T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization M T := baseChange_isLocalization (B := U) (T := FractionRing R) R⁰
  have hC : Function.Injective (algebraMap R U) := Finsupp.single_injective (0 : ℤ)
  have hM : M ≤ U⁰ := by
    rintro a ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap R U) hC).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  letI : Algebra S (T ⊗[U] S) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra B (T ⊗[U] B) := Algebra.TensorProduct.rightAlgebra
  change IsIntegralClosure S U (T ⊗[U] S) → IsIntegralClosure B U (T ⊗[U] B) → Nonempty (S ≃ₐ[U] B) at h
  exact ⟨n, hn, h (finiteEtale_isIntegralClosure_of_localization (S := S) (T := T) M hM)
    (finiteEtale_isIntegralClosure_of_localization (S := B) (T := T) M hM)⟩

set_option maxHeartbeats 1500000 in
/-- If finite étale algebras split over the coefficient ring, then they split
over its Laurent polynomial ring after a positive power base change. -/
theorem finiteEtale_laurentVariable_split_by_power
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed (Polynomial R)] [CharZero (FractionRing R)] [Countable (FractionRing R)]
    (hSplit : ∀ (C : Type) [CommRing C] [Algebra R C] [Module.Finite R C] [Algebra.Etale R C],
      ∃ q : ℕ, Nonempty (C ≃ₐ[R] (Fin q → R)))
    (D : Type) [CommRing D] [Algebra (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] [Algebra.Etale (LaurentPolynomial R) D] :
    ∃ (n : ℕ) (_ : 0 < n) (q : ℕ),
      Nonempty (KummerExtension R n ⊗[LaurentPolynomial R] D ≃ₐ[KummerExtension R n]
        (Fin q → KummerExtension R n)) := by
  obtain ⟨n, hn, he⟩ := finiteEtale_laurentVariable_scalarModel (R := R) D
  let U := KummerExtension R n
  letI : Algebra U R := (kummerAugmentation R n).toRingHom.toAlgebra
  let B := U ⊗[LaurentPolynomial R] D
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
  let C := R ⊗[U] B
  letI : CommRing C := Algebra.TensorProduct.instCommRing
  letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
  let A := U ⊗[R] C
  letI : CommRing A := Algebra.TensorProduct.instCommRing
  letI : Algebra U A := Algebra.TensorProduct.leftAlgebra
  change Nonempty (A ≃ₐ[U] B) at he
  obtain ⟨e⟩ := he
  obtain ⟨q, ⟨f⟩⟩ := hSplit C
  let t := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) f
  let u := Algebra.TensorProduct.piRight R U U (fun _ : Fin q => R)
  let v := AlgEquiv.piCongrRight fun _ : Fin q => Algebra.TensorProduct.rid R U U
  exact ⟨n, hn, q, ⟨e.symm.trans (t.trans (u.trans v))⟩⟩

end

end EValuesFactorization
