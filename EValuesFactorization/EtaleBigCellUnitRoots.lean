import EValuesFactorization.EtaleBigCellConstantUnits
import EValuesFactorization.GaloisTensorSplitting

/-! Generic splitting of finite étale algebras using roots of base units. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- A finite étale domain over a factorial big-cell algebra splits at the
generic fiber after adjoining the positive roots of the base units. -/
theorem HasLaurentBigCell.finiteEtale_domain_splitGeneric_of_unitRoots
    {k A D F L K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [UniqueFactorizationMonoid A] [Algebra k A]
    [CommRing D] [IsDomain D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] [Algebra D L] [IsFractionRing D L] [Algebra A L] [IsScalarTower A D L]
    [Algebra F L] [IsScalarTower A F L] [Field K] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
    (h : HasLaurentBigCell k A)
    (hRoots : ∀ (m : ℕ), 0 < m → ∀ u : Aˣ, ∃ w : K, w ^ m = algebraMap A K (u : A)) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty ((K ⊗[A] D) ≃ₐ[K] (ι → K)) := by
  letI : Algebra k F := ((algebraMap A F).comp (algebraMap k A)).toAlgebra
  letI : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional F L := finiteDimensional_fraction_of_finiteChart (A := A) (B := D)
  obtain ⟨hG, hComm⟩ := h.finiteEtale_fraction_isGalois_and_commute (D := D) (F := F) (L := L)
  letI : IsGalois F L := hG
  letI : IsIntegralClosure D A L := finiteEtale_domain_isIntegralClosure_of_fraction
  let e : D ≃ₐ[A] integralClosure A L :=
    normalizationEquivOfGenericFiber (AlgEquiv.refl : L ≃ₐ[A] L)
  letI : Algebra.Etale A (integralClosure A L) := Algebra.Etale.of_equiv e
  have hUnram : heightOneRamificationPrimes A (integralClosure A L) = ∅ :=
    Set.eq_empty_of_forall_not_mem fun Q hQ => hQ.2 (isUnramifiedAt_of_etale Q.asIdeal)
  have hChar (P : Ideal A) [P.IsPrime] (_ : P.height = 1) : CharZero P.ResidueField := by
    let f := (algebraMap A P.ResidueField).comp (algebraMap k A)
    letI : Algebra k P.ResidueField := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  let Ω := AlgebraicClosure K
  let j : L →ₐ[F] Ω := IsAlgClosed.lift
  let i : K →ₐ[F] Ω := IsScalarTower.toAlgHom F K Ω
  let T := i.fieldRange
  let u : K ≃ₐ[F] T := AlgEquiv.ofInjective i i.injective
  letI : Fintype (L ≃ₐ[F] L) := AlgEquiv.fintype F L
  let m := Nat.card (L ≃ₐ[F] L)
  have hm : 0 < m := Nat.card_pos
  have hRoot (v : Aˣ) : ∃ w : T, w ^ m = algebraMap F T (algebraMap A F (v : A)) := by
    obtain ⟨w, hw⟩ := hRoots m hm v
    refine ⟨u w, ?_⟩
    rw [← map_pow, hw, IsScalarTower.algebraMap_apply A F K, u.commutes]
  have hj (x : L) : j x ∈ T := mem_intermediateField_of_unramified_commutative_galois
    (k := k) hChar hUnram hComm j T hRoot x
  let v : L →ₐ[F] K := u.symm.toAlgHom.comp (j.codRestrict T.toSubalgebra hj)
  letI : IsLocalization (Algebra.algebraMapSubmonoid D A⁰) L := IsIntegralClosure.isLocalization A F L D
  letI : Algebra.IsPushout A F D L := (Algebra.isPushout_of_isLocalization A⁰ F D L).symm
  let f : (F ⊗[A] D) ≃ₐ[F] L := Algebra.IsPushout.equiv A F D L
  let a := (Algebra.TensorProduct.cancelBaseChange A F K K D).symm
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) f
  exact ⟨L ≃ₐ[F] L, inferInstance, ⟨a.trans (b.trans (galoisTensorSplit v))⟩⟩

set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- The required roots give a generic splitting for every finite étale
algebra on the base, including products of domains. -/
theorem HasLaurentBigCell.finiteEtale_splitGeneric_of_unitRoots
    {k A D F K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [UniqueFactorizationMonoid A] [Algebra k A]
    [CommRing D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
    (h : HasLaurentBigCell k A)
    (hRoots : ∀ (m : ℕ), 0 < m → ∀ u : Aˣ, ∃ w : K, w ^ m = algebraMap A K (u : A)) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty ((K ⊗[A] D) ≃ₐ[K] (ι → K)) := by
  classical
  obtain ⟨ι, finite, C, rings, algebras, hC, ⟨e⟩⟩ := finiteEtale_exists_domainComponents (R := A) (S := D)
  letI : Fintype ι := finite
  letI : ∀ i, CommRing (C i) := rings
  letI : ∀ i, Algebra A (C i) := algebras
  have hSplit (i : ι) : ∃ (I : Type) (_ : Fintype I), Nonempty ((K ⊗[A] C i) ≃ₐ[K] (I → K)) := by
    letI : IsDomain (C i) := (hC i).1
    letI : Module.Finite A (C i) := (hC i).2.1
    letI : Algebra.Etale A (C i) := (hC i).2.2
    let L := FractionRing (C i)
    let j : A →+* L := (algebraMap (C i) L).comp (algebraMap A (C i))
    have hj : Function.Injective j :=
      (IsFractionRing.injective (C i) L).comp finiteEtale_domain_algebraMap_injective
    letI : Algebra A L := j.toAlgebra
    letI : IsScalarTower A (C i) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra F L := (IsFractionRing.lift (K := F) hj).toAlgebra
    letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun a =>
      (IsFractionRing.lift_algebraMap (K := F) hj a).symm
    exact h.finiteEtale_domain_splitGeneric_of_unitRoots (F := F) (L := L) hRoots
  choose I hFinite hEquiv using hSplit
  letI : ∀ i, Fintype (I i) := hFinite
  let f := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e
  let g := Algebra.TensorProduct.piRight A K K C
  let v := AlgEquiv.piCongrRight (fun i => (hEquiv i).some)
  let w : (∀ i, I i → K) ≃ₐ[K] ((Σ i, I i) → K) :=
    { toEquiv := (Equiv.piCurry (fun (i : ι) (_ : I i) => K)).symm
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨Σ i, I i, inferInstance, ⟨f.trans (g.trans (v.trans w))⟩⟩

end

end EValuesFactorization
