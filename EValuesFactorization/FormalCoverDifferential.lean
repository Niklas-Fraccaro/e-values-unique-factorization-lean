import EValuesFactorization.FormalCoverSection
import EValuesFactorization.TameTorsorTaylorSection
import FormalAmbientDifferentialField
import Stage38FormalRamification

/-! The formal power cover respects the Euler derivation in the original variable. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE HahnSeries
open scoped LaurentSeries Polynomial

universe u

variable {k : Type u} [Field k] [CharZero k]

local notation "B" => (k⸨X⸩)[X]
local notation "L" => RatFunc k⸨X⸩

local instance (priority := 2500) formalLaurentLogSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) formalLaurentLogGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000

/-- The derivation on the polynomial logarithm over the formal Laurent field,
scaled so that the original Euler coordinate is preserved. -/
def formalLaurentLogDerivation (q : ℕ) : Derivation k B B :=
  derivationOverConstants
    (algebraMap k B ((q : k)⁻¹) • logPolynomialDerivation (q : k)) (fun c => by
      change algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) (algebraMap k B c) = 0
      rw [logPolynomialEuler_algebraMap, mul_zero])

omit [CharZero k] in
private theorem formalLaurentLogDerivation_apply (q : ℕ) (p : B) :
    formalLaurentLogDerivation q p = algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) p := rfl

omit [CharZero k] in
theorem formalLaurentLog_algebraMap (c : k) :
    algebraMap k B c = Polynomial.C (single (0 : ℤ) c) := by
  rw [Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

theorem formalLaurentLogDerivation_to_field (q : ℕ) (hq : q ≠ 0) (p : B) :
    formalAmbientDerivation q hq (algebraMap B L p) =
      algebraMap B L (formalLaurentLogDerivation q p) := by
  rw [formalLaurentLogDerivation_apply q p, map_mul, formalAmbientDerivation_apply]
  change seriesRationalScalar ((q : k)⁻¹) *
    rationalDerivationExtension (logPolynomialDerivation (q : k)) (algebraMap B L p) = _
  rw [rationalDerivationExtension_algebraMap, logPolynomialDerivation_apply,
    formalLaurentLog_algebraMap, seriesRationalScalar]

theorem formalLaurentLogDerivation_powerCover
    (q m : ℕ) (hm : 0 < m) (p : B) :
    formalLaurentLogDerivation (q * m) (stage38_logRamification (K := k) m hm.ne' p) =
      stage38_logRamification (K := k) m hm.ne' (formalLaurentLogDerivation q p) := by
  let e := stage38_logRamification (K := k) m hm.ne'
  rw [formalLaurentLogDerivation_apply, formalLaurentLogDerivation_apply, map_mul, e.commutes,
    Nat.cast_mul, mul_comm (q : k) (m : k), stage38_logRamification_euler, ← mul_assoc]
  have hC : Polynomial.C (single (0 : ℤ) (m : k)) = algebraMap k B (m : k) :=
    (formalLaurentLog_algebraMap (m : k)).symm
  rw [hC, ← map_mul]
  congr 2
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), mul_one]

/-- Refining the ramified coordinate by a formal power cover is differential
on the full Laurent–log fraction field with the normalized Euler derivation. -/
theorem formalRatFuncExpand_differential
    (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (x : L) :
    formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (TateDisk.formalRatFuncExpand k m hm x) =
      TateDisk.formalRatFuncExpand k m hm (formalAmbientDerivation q hq.ne' x) := by
  let E := TateDisk.formalRatFuncExpand k m hm
  let d := formalAmbientDerivation (k := k) q hq.ne'
  let d' := formalAmbientDerivation (k := k) (q * m) (Nat.mul_pos hq hm).ne'
  let i := algebraMap B L
  have hExpansion (p : B) : E (i p) = i (stage38_logRamification m hm.ne' p) :=
    TateDisk.formalRatFuncExpand_algebraMap m hm p
  have h (p : B) : d' (E (i p)) = E (d (i p)) := by
    change formalAmbientDerivation (q * m) _ (E (i p)) = E (formalAmbientDerivation q _ (i p))
    rw [hExpansion, formalLaurentLogDerivation_to_field, formalLaurentLogDerivation_to_field,
      formalLaurentLogDerivation_powerCover q m hm, hExpansion]
  obtain ⟨p, r, _, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  change d' (E (i p / i r)) = E (d (i p / i r))
  simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, h]

/-- An unramified finite abelian torsor over the formal Laurent–log ring has
a horizontal point in the fraction field after finite ramification. The point
extends the prescribed power cover of the base. -/
theorem exists_formalDifferentialPoint_under_powerCover_of_finiteAbelianGroup
    [IsAlgClosed k] {H : Type u} {S : Type*} [CommRing H] [CommRing S] [Algebra k S]
    [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H] [Module.Finite k H]
    [Algebra.FormallyUnramified B S]
    (T : AffineHopfTorsor k B S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hDegree : Module.finrank k H ∣ m)
    (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap B S a) = algebraMap B S (formalLaurentLogDerivation q a)) :
    ∃ (s : S →+* B) (p : S →+* L),
      s.comp (algebraMap B S) = Polynomial.mapRingHom (TateDisk.formalLaurentExpand k m hm) ∧
      p = (algebraMap B L).comp s ∧
      ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (p a) = p (D a) := by
  obtain ⟨s, hs⟩ := exists_formalSection_under_powerCover_of_finiteAbelianGroup T hAbelian hm hDegree
  let i := algebraMap B L
  let E := TateDisk.formalRatFuncExpand k m hm
  let p := i.comp s
  have hp : p.comp (algebraMap B S) = E.comp i := by
    apply RingHom.ext
    intro a
    change i (s (algebraMap B S a)) = E (i a)
    exact (congrArg i (RingHom.congr_fun hs a)).trans (TateDisk.formalRatFuncExpand_algebraMap m hm a).symm
  let d := formalAmbientDerivation (k := k) (q * m) (Nat.mul_pos hq hm).ne'
  have hLower (a : B) : d ((E.comp i) a) = (E.comp i) (formalLaurentLogDerivation q a) :=
    (formalRatFuncExpand_differential q m hq hm (i a)).trans
      (congrArg E (formalLaurentLogDerivation_to_field q hq.ne' a))
  exact ⟨s, p, hs, rfl, commutes_derivation_of_unramified_extension
    (formalLaurentLogDerivation q) D d (E.comp i) p hp hD hLower⟩

end EValuesFactorization
