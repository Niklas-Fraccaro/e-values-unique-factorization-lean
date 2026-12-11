import EValuesFactorization.EtaleBigCellGalois
import EValuesFactorization.EtaleNormalComponents
import EValuesFactorization.AbelianUnramifiedRadicals
import EValuesFactorization.FiniteChartFractionExtension
import EValuesFactorization.NormalizationEtaleCriterion

/-! Splitting over factorial big-cell algebras whose units are constant. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- A connected finite étale cover of a factorial mixed big-cell algebra
with constant units is trivial. -/
theorem HasLaurentBigCell.nonempty_algEquiv_of_finiteEtale_domain_constantUnits
    {k A D : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [UniqueFactorizationMonoid A] [Algebra k A]
    [CommRing D] [IsDomain D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    (h : HasLaurentBigCell k A) (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    Nonempty (A ≃ₐ[A] D) := by
  let F := FractionRing A
  let L := FractionRing D
  have hAD : Function.Injective (algebraMap A D) := finiteEtale_domain_algebraMap_injective
  let j : A →+* L := (algebraMap D L).comp (algebraMap A D)
  have hj : Function.Injective j := (IsFractionRing.injective D L).comp hAD
  letI : Algebra A L := j.toAlgebra
  letI : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hInt (d : D) : IsIntegral A (algebraMap D L d) :=
    IsIntegral.map_of_comp_eq (RingHom.id A) (algebraMap D L) rfl
      (Algebra.IsIntegral.isIntegral (R := A) d)
  letI : Algebra F L := (IsFractionRing.lift (K := F) hj).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := F) hj a).symm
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
  have hUnram : heightOneRamificationPrimes A (integralClosure A L) = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro Q hQ
    exact hQ.2 (isUnramifiedAt_of_etale Q.asIdeal)
  have hChar (P : Ideal A) [P.IsPrime] (_ : P.height = 1) : CharZero P.ResidueField := by
    let f := (algebraMap A P.ResidueField).comp (algebraMap k A)
    letI : Algebra k P.ResidueField := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  let T : IntermediateField F L := ⊥
  letI := AlgEquiv.fintype F L
  let m := Nat.card (L ≃ₐ[F] L)
  have hm : 0 < m := Nat.card_pos
  have hRoots (v : Aˣ) : ∃ w : T, w ^ m = algebraMap F T (algebraMap A F (v : A)) := by
    obtain ⟨a, ha⟩ := hUnits v
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq a hm
    refine ⟨algebraMap F T (algebraMap k F w), ?_⟩
    rw [← map_pow, ← map_pow, hw, ← ha]
    rfl
  have hSurj (x : L) : ∃ y : F, algebraMap F L y = x :=
    IntermediateField.mem_bot.mp (mem_intermediateField_of_unramified_commutative_galois (k := k)
      hChar hUnram hComm (AlgHom.id F L) T hRoots x)
  refine ⟨AlgEquiv.ofBijective (Algebra.ofId A D) ⟨hAD, ?_⟩⟩
  intro d
  obtain ⟨z, hz⟩ := hSurj (algebraMap D L d)
  have hz' : IsIntegral A z := by
    let j := IsScalarTower.toAlgHom A F L
    apply (isIntegral_algHom_iff j j.injective).mp
    change IsIntegral A (algebraMap F L z)
    rw [hz]
    exact hInt d
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz'
  refine ⟨a, (IsFractionRing.injective D L) ?_⟩
  change algebraMap A L a = algebraMap D L d
  rw [IsScalarTower.algebraMap_apply A F L, ha, hz]

set_option maxHeartbeats 1100000 in
/-- Every finite étale algebra over the same base is a finite product of
copies of the base. This includes the empty cover. -/
theorem HasLaurentBigCell.finiteEtale_split_of_constantUnits
    {k A D : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [UniqueFactorizationMonoid A] [Algebra k A]
    [CommRing D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    (h : HasLaurentBigCell k A) (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (D ≃ₐ[A] (ι → A)) := by
  obtain ⟨ι, finite, C, rings, algebras, hC, ⟨e⟩⟩ := finiteEtale_exists_domainComponents (R := A) (S := D)
  letI : ∀ i, CommRing (C i) := rings
  letI : ∀ i, Algebra A (C i) := algebras
  have h' (i : ι) : Nonempty (A ≃ₐ[A] C i) := by
    letI : IsDomain (C i) := (hC i).1
    letI : Module.Finite A (C i) := (hC i).2.1
    letI : Algebra.Etale A (C i) := (hC i).2.2
    exact h.nonempty_algEquiv_of_finiteEtale_domain_constantUnits hUnits
  exact ⟨ι, finite, ⟨e.trans (AlgEquiv.piCongrRight fun i => (h' i).some.symm)⟩⟩

end

end EValuesFactorization
