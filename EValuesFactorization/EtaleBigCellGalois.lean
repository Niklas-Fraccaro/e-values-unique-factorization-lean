import EValuesFactorization.AffineLaurentPowerCover
import EValuesFactorization.EtaleSplitFractionEmbedding

/-! Generic fields of finite étale domains with a mixed Laurent big cell. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The fraction field of a finite étale domain over a principal Laurent
big cell is contained in an abelian Galois power cover of the base. -/
theorem HasLaurentBigCell.finiteEtale_fraction_isGalois_and_commute
    {k A D F L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra k A]
    [CommRing D] [IsDomain D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] [Algebra D L] [IsFractionRing D L] [Algebra A L] [IsScalarTower A D L]
    [Algebra F L] [IsScalarTower A F L] (h : HasLaurentBigCell k A) :
    IsGalois F L ∧ ∀ σ τ : L ≃ₐ[F] L, Commute σ τ := by
  obtain ⟨s, hs, r, n, e, m, hm, q, ⟨hSplit⟩⟩ := h.exists_powerSplit (D := D)
  let R := LaurentLattice (Fin r) k
  let T := LaurentLatticePowerExtension k r m
  let P := MvPolynomial (Fin n) R
  let V := MvPolynomial (Fin n) T
  let S := Localization.Away s
  let U := T ⊗[R] P
  let Q := FractionRing V
  letI : Algebra A P := (e.toRingEquiv.toRingHom.comp (algebraMap A S)).toAlgebra
  letI : Algebra P U := Algebra.TensorProduct.rightAlgebra
  letI : Algebra A U := ((algebraMap P U).comp (algebraMap A P)).toAlgebra
  letI : Algebra P V := MvPolynomial.algebraMvPolynomial
  letI : Algebra A V := ((algebraMap P V).comp (algebraMap A P)).toAlgebra
  let ρ := affineLaurentPowerCoverEquiv k r n m
  let v : U ≃ₐ[A] V :=
    { ρ.toRingEquiv with commutes' := fun a => ρ.commutes (algebraMap A P a) }
  letI : IsDomain U := Function.Injective.isDomain v.toRingHom v.injective
  have hPV : Function.Injective (algebraMap P V) :=
    MvPolynomial.map_injective (laurentLatticePowerMap k r m)
      (laurentLatticePowerMap_injective k r m hm)
  let M := Submonoid.powers s
  have hM : M ≤ A⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  have hAP : Function.Injective (algebraMap A P) :=
    e.injective.comp (IsLocalization.injective S hM)
  have hAU : Function.Injective (algebraMap A U) := by
    intro a b hab
    apply (hPV.comp hAP)
    exact (v.commutes a).symm.trans ((congrArg v hab).trans (v.commutes b))
  letI : Algebra S F :=
    IsLocalization.localizationAlgebraOfSubmonoidLe S F M A⁰ hM
  letI : IsScalarTower A S F :=
    IsLocalization.localization_isScalarTower_of_submonoid_le S F M A⁰ hM
  letI : IsFractionRing S F := IsFractionRing.isFractionRing_of_isLocalization M _ _ hM
  letI : Algebra P F := ((algebraMap S F).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  letI : IsFractionRing P F := (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
    (S := F) e.toRingEquiv).mp inferInstance
  have hAPF (a : A) : algebraMap P F (algebraMap A P a) = algebraMap A F a := by
    change algebraMap S F (e.symm (e (algebraMap A S a))) = algebraMap A F a
    rw [e.symm_apply_apply, ← IsScalarTower.algebraMap_apply A S F]
  letI : Algebra F Q := (affineLaurentPowerFractionMap k r n m hm F).toAlgebra
  letI : Algebra A Q := ((algebraMap V Q).comp (algebraMap A V)).toAlgebra
  have hFPQ (p : P) : algebraMap F Q (algebraMap P F p) =
      algebraMap V Q (algebraMap P V p) := affineLaurentPowerFractionMap_algebraMap k r n m hm F p
  letI : IsScalarTower A F Q := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap V Q (algebraMap P V (algebraMap A P a)) = algebraMap F Q (algebraMap A F a)
    rw [← hFPQ, hAPF]
  obtain ⟨hG, hComm⟩ := affineLaurentPowerCover_isGalois_and_commute k r n m hm F
  letI : IsGalois F Q := hG
  letI : Algebra A (FractionRing U) :=
    ((algebraMap U (FractionRing U)).comp (algebraMap A U)).toAlgebra
  letI : IsScalarTower A U (FractionRing U) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A V Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra A (FractionRing D) :=
    ((algebraMap D (FractionRing D)).comp (algebraMap A D)).toAlgebra
  letI : IsScalarTower A D (FractionRing D) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change U ⊗[A] D ≃ₐ[U] (Fin q → U) at hSplit
  obtain ⟨i⟩ := finiteEtale_fractionEmbedding_of_splitBaseChange hAU hSplit
  let α := (IsLocalization.algEquiv D⁰ L (FractionRing D)).restrictScalars A
  let β := IsFractionRing.algEquivOfAlgEquiv (K := FractionRing U) (L := Q) v
  let j := β.toAlgHom.comp (i.comp α.toAlgHom)
  have hj : j.toRingHom.comp (algebraMap F L) = algebraMap F Q := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    change j (algebraMap F L (algebraMap A F a)) = algebraMap F Q (algebraMap A F a)
    rw [← IsScalarTower.algebraMap_apply A F L, ← IsScalarTower.algebraMap_apply A F Q,
      j.commutes]
  let g : L →ₐ[F] Q :=
    { j.toRingHom with commutes' := fun x => RingHom.congr_fun hj x }
  exact isGalois_and_commute_of_algHom hComm g

end

end EValuesFactorization
