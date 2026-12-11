import EValuesFactorization.AbelianRadicalSpan
import EValuesFactorization.KummerUnitReduction
import Mathlib.FieldTheory.AlgebraicClosure

/-! Absorbing unramified abelian extensions by adjoining roots of base units. -/

namespace EValuesFactorization

set_option maxHeartbeats 1450000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- A subfield containing the required roots of base units contains the
image of every unramified abelian extension of the fraction field. -/
theorem mem_intermediateField_of_unramified_commutative_galois
    {k R F L Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] [Algebra k F] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L] [Field Ω] [Algebra F Ω]
    (hChar : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 → CharZero P.ResidueField)
    (hUnram : heightOneRamificationPrimes R (integralClosure R L) = ∅)
    (hComm : ∀ σ τ : L ≃ₐ[F] L, Commute σ τ)
    (j : L →ₐ[F] Ω) (T : IntermediateField F Ω)
    (hRoots : ∀ v : Rˣ, ∃ w : T, w ^ Nat.card (L ≃ₐ[F] L) =
        algebraMap F T (algebraMap R F (v : R))) (x : L) : j x ∈ T := by
  letI : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  letI : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let n := Nat.card (L ≃ₐ[F] L)
  letI := AlgEquiv.fintype F L
  have hn : 0 < n := Nat.card_pos
  let M := (T.toSubalgebra.restrictScalars k).toSubmodule.comap (j.restrictScalars k).toLinearMap
  have hLe : Submodule.span k {y : L | y ^ n ∈ (⊥ : IntermediateField F L)} ≤ M := by
    apply Submodule.span_le.mpr
    intro y hy
    change j y ∈ T
    by_cases hz : y = 0
    · rw [hz, map_zero]
      exact T.zero_mem
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hy
    have ha₀ : a ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact pow_ne_zero n hz ha.symm
    obtain ⟨v, z, hv⟩ := exists_mul_pow_of_radical_unramified (F := F)
      hChar hUnram n hn (Units.mk0 a ha₀) ha.symm
    obtain ⟨t, ht⟩ := hRoots v
    let b : T := t * algebraMap F T (z : F)
    have hv' : a = algebraMap R F (v : R) * (z : F) ^ n := congrArg Units.val hv
    have hb : (b : Ω) ^ n = j y ^ n := by
      have h : b ^ n = algebraMap F T a := by
        unfold b
        rw [mul_pow, ht, ← map_pow, ← map_mul, ← hv']
      have hb₀ : (b : Ω) ^ n = algebraMap F Ω a := congrArg Subtype.val h
      rw [hb₀, ← j.commutes, ha, map_pow]
    have hb₀ : (b : Ω) ≠ 0 := by
      intro h
      rw [h, zero_pow hn.ne'] at hb
      exact pow_ne_zero n ((map_ne_zero_iff j j.injective).mpr hz) hb.symm
    let c := j y / (b : Ω)
    have hc : c ^ n = 1 := by
      unfold c
      rw [div_pow, hb, div_self (pow_ne_zero n ((map_ne_zero_iff j j.injective).mpr hz))]
    have hInt : IsIntegral k c := IsIntegral.of_pow hn (hc.symm ▸ isIntegral_one)
    have hAlg : c ∈ algebraicClosure k Ω := mem_algebraicClosure_iff.mpr hInt.isAlgebraic
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k Ω)] at hAlg
    obtain ⟨c₀, hc₀⟩ := IntermediateField.mem_bot.mp hAlg
    have hcT : c ∈ T := by
      rw [← hc₀]
      exact T.algebraMap_mem (algebraMap k F c₀)
    exact (div_mul_cancel₀ (j y) hb₀) ▸ T.mul_mem hcT b.property
  rw [span_radicals_of_commutative_galois hComm] at hLe
  exact hLe (Submodule.mem_top : x ∈ (⊤ : Submodule k L))

end EValuesFactorization
