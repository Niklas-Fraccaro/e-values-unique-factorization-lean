import EValuesFactorization.FormalCoverEulerPrefactor
import EValuesFactorization.FormalCoverSourceEquation
import EValuesFactorization.FormalInfinityRankGauge
import EValuesFactorization.RankedFourierKummerSource

/-! The two literal local cover frames give one ranked Fourier source. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

theorem deckFractions_distinct {q : ℕ} (hq : 0 < q)
    {i j : Fin q} (hij : i ≠ j) (r : ℤ) :
    ((i.val : ℚ) / (q : ℚ)) - ((j.val : ℚ) / (q : ℚ)) ≠ (r : ℚ) := by
  intro h
  have hq' : 0 < (q : ℚ) := Nat.cast_pos.mpr hq
  have hi : 0 ≤ (i.val : ℚ) / (q : ℚ) := div_nonneg (Nat.cast_nonneg _) hq'.le
  have hj : 0 ≤ (j.val : ℚ) / (q : ℚ) := div_nonneg (Nat.cast_nonneg _) hq'.le
  have hi₁ : (i.val : ℚ) / (q : ℚ) < 1 := (div_lt_one hq').mpr (by exact_mod_cast i.isLt)
  have hj₁ : (j.val : ℚ) / (q : ℚ) < 1 := (div_lt_one hq').mpr (by exact_mod_cast j.isLt)
  have hrL : (-1 : ℤ) < r := by
    exact_mod_cast (show (-1 : ℚ) < (r : ℚ) by linarith)
  have hrU : r < 1 := by
    exact_mod_cast (show (r : ℚ) < 1 by linarith)
  have hr : r = 0 := by omega
  rw [hr, Int.cast_zero, sub_eq_zero] at h
  apply hij
  apply Fin.ext
  exact_mod_cast (div_left_inj' hq'.ne').mp h

set_option maxHeartbeats 1500000 in
/-- The source entries come from exact coefficients of the deck frame at
the origin. The deck frame at infinity supplies a unit Laurent gauge whose
error has strictly positive order. One rational twist serves both results. -/
theorem exists_rankedFourierSource_of_coverDeckFrames
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (w : ι → Fin q) (wi : ι → Fin qi)
    (A : Matrix ι ι (LaurentPolynomial k)) (phase : ι → k)
    (Y₀ Yinf : (Matrix ι ι B)ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hD₀ : Y₀.val.map (formalLogRescale ζ) =
      Y₀.val * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val)))
    (hYinf : matrixDerivative (formalInfinityLaurentLogDerivation qi) Yinf.val +
      Yinf.val * Matrix.diagonal (fun j => algebraMap k B (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k qi hqi)).map
          Polynomial.C * Yinf.val)
    (hDinf : Yinf.val.map (formalLogRescale ζi) =
      Yinf.val * Matrix.diagonal (fun j => algebraMap k B ((ζi : k) ^ (wi j).val))) :
    ∃ (p : Matrix ι ι B) (c : ℚ),
      (∀ i j d n, ((p i j).coeff d).coeff n =
        ((Y₀.val i j).coeff d).coeff ((q : ℤ) * n + (w j).val)) ∧
      IsUnit (p.map fun f => f.coeff 0) ∧
      (∀ a : Fin q, ∀ r : ℤ, (a.val : ℚ) / (q : ℚ) + c ≠ (r : ℚ)) ∧
      (FiniteDimensional (RatFunc k) (RationalFourierSpace (fourierKummerTwist (c : k) A)) ∧
        Module.finrank (RatFunc k) (RationalFourierSpace (fourierKummerTwist (c : k) A)) = Fintype.card ι) ∧
      ∀ j i, generalizedLogOrdinaryDerivative ((((w j).val : ℚ) / (q : ℚ) + c : ℚ) : k)
          (logPolynomialToCoefficientSeries (p i j)) =
        ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ*
          (fourierKummerTwist (c : k) A).map logLaurentPolynomialEmbedding) i := by
  let a (j : Fin q) : ℚ := (j.val : ℚ) / (q : ℚ)
  let U := single (1 : ℤ) (1 : k) • (A.map (laurentPolynomialToSeries (k := k)))ᵀ
  have hCast (j : Fin q) : (a j : k) = (j.val : k) / (q : k) := by
    simp [a, Rat.cast_div]
  obtain ⟨F, N, hN, hw, _, hF⟩ :=
    exists_formalCoverEulerPrefactor_of_deckFrame hq ζ hζ w U Y₀ hY₀ hD₀
  have hSupport (i j : ι) (h : N i j ≠ 0) : a (w i) = a (w j) := by rw [hw i j h]
  have hFEq : F.val.map laurentEuler + F.val *
      (HahnSeries.C : k →+* L).mapMatrix (N + Matrix.diagonal (fun j => (a (w j) : k))) =
        (laurentIntegerMonomial (K := k) 1 • (A.map laurentPolynomialToSeries)ᵀ) * F.val := by
    have hScalar (M : Matrix ι ι k) :
        (HahnSeries.C : k →+* L).mapMatrix M = M.map (algebraMap k L) :=
      Matrix.ext fun i j => (LaurentSeries.algebraMap_apply k (M i j)).symm
    rw [hScalar]
    change _ = U * F.val
    simpa only [hCast] using hF
  obtain ⟨H₀, _, hNil, hComm, hG₀⟩ :=
    exists_originRankGauge_of_laurentEuler A a w F N hN hSupport hFEq
  obtain ⟨p, hp, hp₀, hSource⟩ := exists_formalCoverSourceEquations_of_deckFrame hq ζ hζ w A Y₀.val hY₀ hD₀
  have hSrc (j i : ι) : generalizedLogOrdinaryDerivative (a (w j) : k)
      (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i := by
    rw [hCast]
    exact hSource j i
  obtain ⟨Hinf, Rinf, hRinf, _, hGinf⟩ := exists_infinityRankGauge_of_deckFrame hqi ζi hζi wi A phase Yinf hYinf hDinf
  have hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ) := by
    intro i j hij r
    exact deckFractions_distinct hq hij r
  obtain ⟨c, hc, _, hrank, hSrc'⟩ := exists_ranked_kummerTwistedSourceFrame
    A a w hDistinct p H₀ Hinf Nᵀ (Matrix.diagonal phase) Rinf
    hNil hComm hRinf hG₀ hGinf hSrc
  exact ⟨p, c, hp, hp₀ Y₀.isUnit, hc, hrank, hSrc'⟩

end EValuesFactorization
