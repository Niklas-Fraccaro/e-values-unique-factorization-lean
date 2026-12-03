import EValuesFactorization.GenericReciprocalPullback
import EValuesFactorization.NumberFieldBombieriGalochkin

/-! Transporting the reciprocal-coordinate generic radius to every finite place. -/

noncomputable section

open NumberField Polynomial StrictEUnit
open scoped Matrix NNReal ENNReal

namespace EValuesFactorization

section Coefficients

variable {K L : Type*} [Field K] [Field L]

private def rationalCoefficientsMap (f : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective f f.injective))

private theorem rationalCoefficientsMap_polynomial (f : K →+* L) (P : K[X]) :
    rationalCoefficientsMap f (algebraMap K[X] (RatFunc K) P) =
      algebraMap L[X] (RatFunc L) (P.map f) := by
  have h := RatFunc.map_apply_div (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective f f.injective)) P 1
  simpa only [map_one, div_one] using h

private theorem rationalCoefficientsMap_reciprocal_polynomial (f : K →+* L)
    (n : ℕ) (hn : n ≠ 0) (P : K[X]) :
    rationalCoefficientsMap f (rationalFourierReciprocal n hn (algebraMap K[X] (RatFunc K) P)) =
      rationalFourierReciprocal n hn (algebraMap L[X] (RatFunc L) (P.map f)) := by
  let e := algebraMap K[X] (RatFunc K)
  let e' := algebraMap L[X] (RatFunc L)
  let φ := rationalCoefficientsMap f
  let σ := rationalFourierReciprocal (K := K) n hn
  let σ' := rationalFourierReciprocal (K := L) n hn
  have h : (φ.comp σ.toRingHom).comp e = (σ'.toRingHom.comp e').comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      have hC : e (Polynomial.C a) = algebraMap K (RatFunc K) a := by
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      have hC' : e' (Polynomial.C (f a)) = algebraMap L (RatFunc L) (f a) := by
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      change φ (σ (e (Polynomial.C a))) = σ' (e' ((Polynomial.C a).map f))
      rw [Polynomial.map_C, hC, hC', σ.commutes, σ'.commutes, ← hC,
        rationalCoefficientsMap_polynomial, Polynomial.map_C, hC']
    · have hX : φ (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc L) := by
        rw [← RatFunc.algebraMap_X, rationalCoefficientsMap_polynomial, Polynomial.map_X, RatFunc.algebraMap_X]
      change φ (σ (e X)) = σ' (e' ((X : K[X]).map f))
      rw [Polynomial.map_X, RatFunc.algebraMap_X, RatFunc.algebraMap_X, rationalFourierReciprocal_X,
        rationalFourierReciprocal_X, map_inv₀, map_pow, hX]
  exact RingHom.congr_fun h P

/-- Coefficientwise base change carries the two Fourier clearings to the
same reciprocal-coordinate chain rule identity. -/
theorem cross_reciprocalEulerClearing_after_map {d : ℕ} (f : K →+* L)
    (m : ℕ) (hm : m ≠ 0) (B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T S : K[X]) (U V : Matrix (Fin d) (Fin d) K[X])
    (hOriginal : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * B i j)
    (hEuler : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) =
      algebraMap K[X] (RatFunc K) S * ((m : K) • rationalFourierEulerMatrix m hm B) i j)
    (i j : Fin d) :
    let e := algebraMap L[X] (RatFunc L)
    let σ := rationalFourierReciprocal (K := L) m hm
    e ((V i j).map f) * σ (e (T.map f)) = e (S.map f * X) *
      stage14_rationalOrdinaryDerivation (σ RatFunc.X) * σ (e ((U i j).map f)) := by
  let e := algebraMap K[X] (RatFunc K)
  let σ := rationalFourierReciprocal (K := K) m hm
  let φ := rationalCoefficientsMap f
  let e' := algebraMap L[X] (RatFunc L)
  let σ' := rationalFourierReciprocal (K := L) m hm
  have hGlobal : e (V i j) * σ (e T) =
      e S * (-(m : RatFunc K) * σ RatFunc.X) * σ (e (U i j)) := by
    rw [hEuler, hOriginal, map_mul, rationalFourierEulerMatrix_scaled_apply]
    ring
  have hσX : φ (σ RatFunc.X) = σ' RatFunc.X := by
    calc
      _ = φ (σ (e X)) := by rw [RatFunc.algebraMap_X]
      _ = σ' (e' (Polynomial.X.map f)) := rationalCoefficientsMap_reciprocal_polynomial f m hm X
      _ = _ := by rw [Polynomial.map_X, RatFunc.algebraMap_X]
  have hD : (RatFunc.X : RatFunc L) * stage14_rationalOrdinaryDerivation (σ' RatFunc.X) =
      -(m : RatFunc L) * σ' RatFunc.X := by
    rw [rationalFourierReciprocal_X]
    exact rationalOrdinaryDerivation_reciprocalPower_mul_X m (Nat.pos_of_ne_zero hm)
  have h := congrArg φ hGlobal
  change φ (e (V i j) * σ (e T)) =
    φ (e S * (-(m : RatFunc K) * σ RatFunc.X) * σ (e (U i j))) at h
  have hMap (P : K[X]) : φ (e P) = e' (P.map f) :=
    rationalCoefficientsMap_polynomial f P
  have hMapRec (P : K[X]) : φ (σ (e P)) = σ' (e' (P.map f)) :=
    rationalCoefficientsMap_reciprocal_polynomial f m hm P
  simp only [map_mul, map_neg, map_natCast, hσX, hMap, hMapRec] at h
  change e' ((V i j).map f) * σ' (e' (T.map f)) = e' (S.map f * X) *
    stage14_rationalOrdinaryDerivation (σ' RatFunc.X) * σ' (e' ((U i j).map f))
  rw [h, ← hD, map_mul, RatFunc.algebraMap_X]
  ring

end Coefficients

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

set_option maxHeartbeats 1700000 in
/-- The ordinary Fourier clearing has at least the generic defect of the
reciprocal ramified clearing, at each actual finite place. -/
theorem finitePlace_rationalFourierEuler_defect_le
    (v : FinitePlace K) (m : ℕ) (hm : m ≠ 0) (B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hOriginal : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * B i j)
    (hEuler : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) =
      algebraMap K[X] (RatFunc K) S * ((m : K) • rationalFourierEulerMatrix m hm B) i j) :
    numberFieldConnectionDefect (S * X) V v ≤ numberFieldConnectionDefect T U v := by
  let L := FinitePlacePadicCompletion v
  let f := finitePlacePadicEmbedding v
  let e' := algebraMap L[X] (RatFunc L)
  let σ' := rationalFourierReciprocal (K := L) m hm
  let T' := finitePlacePolynomial v T
  let S' := finitePlacePolynomial v S
  let U' := finitePlacePolynomialMatrix v U
  let V' := finitePlacePolynomialMatrix v V
  have hT' : T' ≠ 0 := by
    change T.map f ≠ 0
    exact (Polynomial.map_ne_zero_iff f.injective).mpr hT
  have hS' : S' ≠ 0 := by
    change S.map f ≠ 0
    exact (Polynomial.map_ne_zero_iff f.injective).mpr hS
  have hLink (i j : Fin d) : e' (V' i j) * σ' (e' T') =
      e' (S' * X) * stage14_rationalOrdinaryDerivation (σ' RatFunc.X) * σ' (e' (U' i j)) := by
    exact cross_reciprocalEulerClearing_after_map f m hm B T S U V hOriginal hEuler i j
  have hRad := gaussPointMatrixCappedRadius_le_of_reciprocalPowerPullback m (Nat.pos_of_ne_zero hm)
    σ' (rationalFourierReciprocal_X m hm) T' (S' * X) hT' (mul_ne_zero hS' X_ne_zero) U' V' hLink
  have hTop : gaussPointMatrixCappedRadius (S' * X) V' 0 ≠ ⊤ := by
    unfold gaussPointMatrixCappedRadius
    exact ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hDefect := radiusDefect_antitone (π := 1) zero_lt_one
    (gaussPointMatrixCappedRadius_toReal_pos_padic (finitePlaceRationalPrime v) T' hT' U' 0)
    (ENNReal.toReal_mono hTop hRad)
  simpa only [numberFieldConnectionDefect, numberFieldConnectionGenericRadius, T', S', U', V',
    finitePlacePolynomial, Polynomial.map_mul, Polynomial.map_X] using hDefect

end EValuesFactorization
