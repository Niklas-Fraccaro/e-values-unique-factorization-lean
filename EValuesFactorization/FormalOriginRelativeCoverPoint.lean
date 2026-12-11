import EValuesFactorization.FormalCoverDifferential
import EValuesFactorization.FormalInfinityRelativeCoverPoint

/-! Lift a selected origin realization along a finite abelian differential cover. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE
open scoped LaurentSeries Polynomial

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

local notation "B" => (LaurentSeries k)[X]

set_option maxHeartbeats 1300000 in
/-- The horizontal lower point at the origin extends to the same finite
abelian cover after a positive multiple of the kernel degree. -/
theorem exists_formalOriginRelativeCoverPoint
    {H R S : Type u} [CommRing H] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [HopfAlgebra k H] [Module.Finite k H] [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor k R S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    (q : ℕ) {m : ℕ} (hm : 0 < m) (hDegree : Module.finrank k H ∣ m)
    (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (b : R →ₐ[k] B) (hb : ∀ a, formalLaurentLogDerivation q (b a) = b (δ a)) :
    ∃ s : S →ₐ[k] B,
      (∀ a, s (algebraMap R S a) = stage38_logRamification m hm.ne' (b a)) ∧
      ∀ a, formalLaurentLogDerivation (q * m) (s a) = s (D a) := by
  let β := stage38_logRamification (K := k) m hm.ne'
  have hRoots (n : ℕ) (hn : n ∣ m) (a : Bˣ) : ∃ x : B, x ^ n = β a.val := by
    obtain ⟨c, hc, hC⟩ := Polynomial.isUnit_iff.mp a.isUnit
    obtain ⟨x, hx⟩ := exists_formalLaurentRoot_under_powerCover m hm c hc.ne_zero
    obtain ⟨e, he⟩ := hn
    refine ⟨Polynomial.C (x ^ e), ?_⟩
    rw [← hC, ← map_pow, ← pow_mul, mul_comm e n, ← he, hx]
    change Polynomial.C (TateDisk.formalLaurentExpand k m hm c) =
      Polynomial.map (TateDisk.formalLaurentExpand k m hm) (Polynomial.C c)
    rw [Polynomial.map_C]
  obtain ⟨s, hs⟩ := exists_section_after_lowerPoint_of_unitRoots T hAbelian hDegree b β hRoots
  refine ⟨s, hs, ?_⟩
  have hMatch : s.toRingHom.comp (algebraMap R S) = β.toRingHom.comp b.toRingHom :=
    RingHom.ext fun a => hs a
  apply commutes_derivation_of_unramified_extension (R := R) (S := S) (E := B) δ D _
    (β.toRingHom.comp b.toRingHom) s.toRingHom hMatch hD
  intro a
  change formalLaurentLogDerivation (q * m) (β (b a)) = β (b (δ a))
  rw [formalLaurentLogDerivation_powerCover q m hm (b a), hb]

end

end EValuesFactorization
