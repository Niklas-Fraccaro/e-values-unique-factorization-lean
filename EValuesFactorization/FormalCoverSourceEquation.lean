import EValuesFactorization.FormalCoverLogColumnDescent
import EValuesFactorization.RationalFourierLogRow
import LogSolutionConnectionIntertwining
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The deck columns give the actual source equations used by Fourier. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

local instance (priority := 2500) coverSourceSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) coverSourceGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000

private theorem formalLaurentLogDerivation_one (f : B) :
    formalLaurentLogDerivation 1 f = logPolynomialEuler 1 f := by
  change algebraMap k B (((1 : ℕ) : k)⁻¹) * logPolynomialEuler (((1 : ℕ) : k)) f = _
  simp only [Nat.cast_one, inv_one, map_one, one_mul]

private theorem formalLaurentLogDerivation_monomial_scale (q : ℕ) (w : ℤ) :
    formalLaurentLogDerivation q (Polynomial.C (single w (1 : k))) =
      Polynomial.C (single w 1) * algebraMap k B ((w : k) / (q : k)) := by
  have hE : laurentEuler (single w (1 : k)) = single w (w : k) := by
    apply HahnSeries.ext
    funext j
    rw [laurentEuler_coeff, coeff_single, coeff_single]
    split_ifs with h
    · rw [← h, mul_one]
    · rw [mul_zero]
  change algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) (Polynomial.C (single w 1)) = _
  rw [logPolynomialEuler_C, hE, formalLaurentLog_algebraMap, formalLaurentLog_algebraMap,
    ← map_mul, ← map_mul, single_mul_single, single_mul_single, zero_add, add_zero, one_mul,
    div_eq_mul_inv, mul_comm ((q : k)⁻¹)]

set_option maxHeartbeats 1300000 in
/-- The literal log-polynomial entries extracted from the lifted origin
frame satisfy the original ordinary row system with their rational deck
exponents. Their coefficients are retained exactly under extraction. -/
theorem exists_formalCoverSourceEquations_of_deckFrame
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (w : ι → Fin q)
    (A : Matrix ι ι (LaurentPolynomial k)) (Y : Matrix ι ι B)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y)
    (hDeck : Y.map (formalLogRescale ζ) =
      Y * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val))) :
    ∃ p : Matrix ι ι B,
      (∀ i j d n, ((p i j).coeff d).coeff n =
        ((Y i j).coeff d).coeff ((q : ℤ) * n + (w j).val)) ∧
      (IsUnit Y → IsUnit (p.map fun f => f.coeff 0)) ∧
      ∀ j i, generalizedLogOrdinaryDerivative (((w j).val : k) / (q : k))
        (logPolynomialToCoefficientSeries (p i j)) =
          ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i := by
  let e := TateDisk.formalLaurentExpand k q hq
  let β := stage38_logRamification (K := k) q hq.ne'
  let m (j : ι) : B := Polynomial.C (single ((w j).val : ℤ) 1)
  let r (j : ι) : k := ((w j).val : k) / (q : k)
  let U := single (1 : ℤ) (1 : k) • (A.map (laurentPolynomialToSeries (k := k)))ᵀ
  have hEntry (i j : ι) : ∃ f : B, Y i j = m j * β f ∧
      ∀ d n, (f.coeff d).coeff n = ((Y i j).coeff d).coeff ((q : ℤ) * n + (w j).val) := by
    apply exists_formalLogPrefactor_of_rescale_eigen hq ζ hζ
    have h := congrArg (fun M : Matrix ι ι B => M i j) hDeck
    change formalLogRescale ζ (Y i j) =
      (Y * Matrix.diagonal (fun l => algebraMap k B ((ζ : k) ^ (w l).val))) i j at h
    simpa only [Matrix.mul_diagonal, zpow_natCast] using h
  choose p hp hCoeff using hEntry
  have hUnit (hYunit : IsUnit Y) : IsUnit ((Matrix.of p : Matrix ι ι B).map (fun f => f.coeff 0)) := by
    let c := Polynomial.constantCoeff (R := L)
    let P₀ := (Matrix.of p : Matrix ι ι B).map (fun f => f.coeff 0)
    have hC₀ : c.mapMatrix Y = e.mapMatrix P₀ * Matrix.diagonal (fun j => single ((w j).val : ℤ) 1) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_diagonal]
      have h := congrArg (fun t : B => t.coeff 0) (hp i j)
      change (Y i j).coeff 0 = (Polynomial.C (single ((w j).val : ℤ) 1) * (p i j).map e).coeff 0 at h
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at h
      exact h.trans (mul_comm _ _)
    have hDetC₀ : IsUnit (c.mapMatrix Y).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hYunit.map c.mapMatrix)
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro h
    rw [hC₀, Matrix.det_mul, ← RingHom.map_det, h, map_zero, zero_mul] at hDetC₀
    exact not_isUnit_zero hDetC₀
  refine ⟨p, hCoeff, hUnit, ?_⟩
  have hβD (f : B) : formalLaurentLogDerivation q (β f) =
      β (logPolynomialEuler 1 f) := by
    have h := formalLaurentLogDerivation_powerCover (k := k) 1 q hq f
    simpa only [one_mul, formalLaurentLogDerivation_one, β] using h
  have hβScalar (c : k) : β (algebraMap k B c) = algebraMap k B c := β.commutes c
  have hβC (f : L) : β (Polynomial.C f) = Polynomial.C (e f) := Polynomial.map_C _
  have hTwisted (c : k) (f : B) : β (twistedLogPolynomialEuler c f) =
      β (logPolynomialEuler 1 f) + algebraMap k B c * β f := by
    rw [twistedLogPolynomialEuler_ring_formula, C_apply, ← formalLaurentLog_algebraMap,
      map_add β, map_mul β, hβScalar]
  have hDiff (i j : ι) : twistedLogPolynomialEuler (r j) (p i j) =
      ∑ l, Polynomial.C (U i l) * p l j := by
    apply stage38_logRamification_injective q hq.ne'
    have hm : m j ≠ 0 := Polynomial.C_ne_zero.mpr (single_ne_zero one_ne_zero)
    apply mul_left_cancel₀ hm
    have h := congrArg (fun M : Matrix ι ι B => M i j) hY
    change formalLaurentLogDerivation q (Y i j) =
      ∑ l, Polynomial.C (e (U i l)) * Y l j at h
    rw [hp i j, Derivation.leibniz, hβD, formalLaurentLogDerivation_monomial_scale,
      Int.cast_natCast] at h
    simp only [hp, smul_eq_mul, ← hβC] at h
    change m j * β (logPolynomialEuler 1 (p i j)) +
      β (p i j) * (m j * algebraMap k B (r j)) = _ at h
    change m j * β (twistedLogPolynomialEuler (r j) (p i j)) =
      m j * β (∑ l, Polynomial.C (U i l) * p l j)
    rw [hTwisted, map_sum β, Finset.mul_sum, mul_add]
    simp only [map_mul β]
    convert h using 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      ring
  intro j i
  have h := congrArg (logPolynomialToCoefficientSeries (K := k)) (hDiff i j)
  rw [logPolynomialToCoefficientSeries_twistedEuler, map_sum] at h
  have hA (l : ι) : logPolynomialToCoefficientSeries (Polynomial.C (U i l)) =
      single (1 : ℤ) (1 : k[X]) * logLaurentPolynomialEmbedding (A l i) := by
    rw [logPolynomialToCoefficientSeries_C]
    change logLaurentCoefficientMap (single (1 : ℤ) (1 : k) * laurentPolynomialToSeries (A l i)) = _
    rw [map_mul, logLaurentCoefficientMap_single, map_one]
    rfl
  simp only [map_mul, hA, mul_assoc, ← Finset.mul_sum] at h
  change single (-1 : ℤ) (1 : k[X]) * twistedLogCoefficientEuler (r j)
    (logPolynomialToCoefficientSeries (p i j)) =
      ∑ l, logPolynomialToCoefficientSeries (p l j) * logLaurentPolynomialEmbedding (A l i)
  have hEuler : twistedLogCoefficientEuler (r j) (logPolynomialToCoefficientSeries (p i j)) =
      twistedPolynomialCoefficientEuler (r j) (logPolynomialToCoefficientSeries (p i j)) := by
    apply HahnSeries.ext
    funext n
    rw [twistedPolynomialCoefficientEuler_coeff]
    rfl
  rw [hEuler, h, ← mul_assoc, single_mul_single, neg_add_cancel, one_mul, single_zero_one, one_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end EValuesFactorization
