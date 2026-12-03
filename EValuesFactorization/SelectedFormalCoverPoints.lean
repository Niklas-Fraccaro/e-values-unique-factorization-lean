import EValuesFactorization.FormalInfinityRelativeCoverPoint
import EValuesFactorization.IntegralDominantMap

/-! The two local evaluations lift along one finite étale differential cover. -/

noncomputable section

open StrictEUnit WideE
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

universe u

variable {k H R S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [CommRing R] [CommRing S] [IsDomain S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [HopfAlgebra k H] [Module.Finite k H] [Module.Finite R S] [Algebra.Etale R S]
  {α : Type*}

local notation "B" => (LaurentSeries k)[X]
local notation "P" => LaurentLattice α B

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The origin and infinity points use the same upper derivation, with the
original Euler-to-ordinary multiplier at infinity. The upper origin point
is injective because it lies over the prescribed injective lower origin. -/
theorem exists_sameDifferentialFormalCoverPoints
    (T : AffineHopfTorsor k R S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    (q₀ qi : ℕ) {m : ℕ} (hm : 0 < m) (hDegree : Module.finrank k H ∣ m)
    (w : (α →₀ ℤ) →+ k) (δ : Derivation k R R) (z : R)
    (b₀ : R →ₐ[k] B) (hb₀ : Function.Injective b₀)
    (hOrigin : ∀ a, formalLaurentLogDerivation q₀ (b₀ a) = b₀ (δ a))
    (bi : R →ₐ[k] P)
    (hInfinity : ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation qi) w (bi a) =
      bi (z * δ a)) :
    ∃ (D : Derivation k S S) (s₀ : S →ₐ[k] B) (si : S →ₐ[k] P),
      (∀ a, D (algebraMap R S a) = algebraMap R S (δ a)) ∧
      (∀ a, s₀ (algebraMap R S a) = stage38_logRamification m hm.ne' (b₀ a)) ∧
      (∀ a, formalLaurentLogDerivation (q₀ * m) (s₀ a) = s₀ (D a)) ∧
      Function.Injective s₀ ∧
      (∀ a, si (algebraMap R S a) = formalPhasePowerCover m hm (bi a)) ∧
      ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation (qi * m)) ((m : k)⁻¹ • w) (si a) =
        si (algebraMap R S z * D a) := by
  let β := stage38_logRamification (K := k) m hm.ne'
  have hRoots (n : ℕ) (hn : n ∣ m) (a : Bˣ) : ∃ x : B, x ^ n = β a.val := by
    obtain ⟨c, hc, hC⟩ := Polynomial.isUnit_iff.mp a.isUnit
    obtain ⟨b, hb⟩ := exists_formalLaurentRoot_under_powerCover m hm c hc.ne_zero
    obtain ⟨d, hd⟩ := hn
    refine ⟨Polynomial.C (b ^ d), ?_⟩
    change (Polynomial.C (b ^ d)) ^ n =
      a.val.map (TateDisk.formalLaurentExpand k m hm)
    rw [← hC, Polynomial.map_C, ← map_pow, ← pow_mul, mul_comm d n, ← hd, hb]
  obtain ⟨s₀, hs₀⟩ := exists_section_after_lowerPoint_of_unitRoots (k := k) (H := H)
    (R := R) (S := S) (L := B) (m := m) T hAbelian hDegree b₀ β hRoots
  obtain ⟨D, hD, _⟩ := existsUnique_derivationOverConstants_of_formallyEtale (S := S) δ
  have hMatch : s₀.toRingHom.comp (algebraMap R S) = β.toRingHom.comp b₀.toRingHom :=
    RingHom.ext fun a => hs₀ a
  have h₀ : ∀ a, formalLaurentLogDerivation (q₀ * m) (s₀ a) = s₀ (D a) := by
    apply commutes_derivation_of_unramified_extension (R := R) (S := S) (E := B) δ D _
      (β.toRingHom.comp b₀.toRingHom) s₀.toRingHom hMatch hD
    intro a
    change formalLaurentLogDerivation (q₀ * m) (β (b₀ a)) = β (b₀ (δ a))
    rw [formalLaurentLogDerivation_powerCover q₀ m hm, hOrigin]
  let δi : Derivation k R R := z • δ
  let Di : Derivation k S S := (algebraMap R S z) • D
  have hDi (a : R) : Di (algebraMap R S a) = algebraMap R S (δi a) := by
    change algebraMap R S z * D (algebraMap R S a) = algebraMap R S (z * δ a)
    rw [hD, map_mul]
  obtain ⟨si, hsi, hᵢ⟩ := exists_formalInfinityRelativeCoverPoint T hAbelian qi hm hDegree w δi Di hDi bi hInfinity
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hBaseInj : Function.Injective (s₀.toRingHom.comp (algebraMap R S)) := by
    rw [hMatch]
    exact (stage38_logRamification_injective m hm.ne').comp hb₀
  have hInj : Function.Injective s₀ :=
    ringHom_injective_of_integral_of_base_injective (A := R) (S := S) (L := B) s₀.toRingHom hBaseInj
  exact ⟨D, s₀, si, hD, hs₀, h₀, hInj, hsi, hᵢ⟩

end EValuesFactorization
