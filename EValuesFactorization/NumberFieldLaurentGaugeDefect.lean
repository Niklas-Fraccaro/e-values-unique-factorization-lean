import EValuesFactorization.ClearedLaurentEulerGaussGauge
import EValuesFactorization.LaurentCoefficientDerivation
import EValuesFactorization.NumberFieldBombieriGalochkin

/-! Finite Laurent basis changes preserve the generic-radius budget at every finite place. -/

noncomputable section

open NumberField LaurentPolynomial
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

private theorem mapLaurentPolynomialCoefficients_toLaurent
    {K F : Type*} [Field K] [Field F] (e : K →+* F) (p : K[X]) :
    mapLaurentPolynomialCoefficients e (Polynomial.toLaurent p) = Polynomial.toLaurent (p.map e) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      mapLaurentPolynomialCoefficients_C_mul_T, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.toLaurent_C_mul_X_pow]

private theorem mapLaurentPolynomialCoefficients_euler
    {K F : Type*} [Field K] [Field F] (e : K →+* F) (p : LaurentPolynomial K) :
    mapLaurentPolynomialCoefficients e (finiteLaurentEuler p) =
      finiteLaurentEuler (mapLaurentPolynomialCoefficients e p) := by
  apply Finsupp.ext
  intro n
  change e ((n : K) * p n) = (n : F) * e (p n)
  rw [map_mul, map_intCast]

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin d

/-- The two polynomial clearings connected by a finite Laurent basis
change have the same generic defect over each completion. -/
theorem numberFieldConnectionDefect_eq_of_clearedLaurentEulerGauge
    (T : K[X]) (hT : T ≠ 0) (U V : Matrix ι ι K[X])
    (P : (Matrix ι ι (LaurentPolynomial K))ˣ)
    (hGauge : Polynomial.toLaurent T • P.val.map finiteLaurentEuler +
      P.val * Polynomial.toLaurent.mapMatrix V = Polynomial.toLaurent.mapMatrix U * P.val)
    (v : FinitePlace K) :
    numberFieldConnectionDefect (T * Polynomial.X) U v =
      numberFieldConnectionDefect (T * Polynomial.X) V v := by
  let F := FinitePlacePadicCompletion v
  let e := finitePlacePadicEmbedding v
  let η := mapLaurentPolynomialCoefficients e
  let Φ : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι (LaurentPolynomial F) := η.mapMatrix
  let Pv := Units.map Φ.toMonoidHom P
  let Tv := finitePlacePolynomial v T
  let Uv := finitePlacePolynomialMatrix v U
  let Vv := finitePlacePolynomialMatrix v V
  have hTv : Tv ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hT
  have hPolynomial (M : Matrix ι ι K[X]) :
      Φ (Polynomial.toLaurent.mapMatrix M) = Polynomial.toLaurent.mapMatrix (finitePlacePolynomialMatrix v M) :=
    Matrix.ext fun i j => mapLaurentPolynomialCoefficients_toLaurent e (M i j)
  have hScale (M : Matrix ι ι (LaurentPolynomial K)) :
      Φ (Polynomial.toLaurent T • M) = Polynomial.toLaurent Tv • Φ M := by
    apply Matrix.ext
    intro i j
    change η (Polynomial.toLaurent T * M i j) = Polynomial.toLaurent Tv * η (M i j)
    rw [map_mul, mapLaurentPolynomialCoefficients_toLaurent]
    rfl
  have hEuler : Φ (P.val.map finiteLaurentEuler) = Pv.val.map finiteLaurentEuler :=
    Matrix.ext fun i j => mapLaurentPolynomialCoefficients_euler e (P.val i j)
  have h := congrArg Φ hGauge
  rw [map_add, map_mul, map_mul, hPolynomial, hPolynomial, hScale, hEuler] at h
  have hGauss := gaussPointMatrixCappedRadius_eq_of_clearedLaurentEulerGauge 0 Tv hTv Uv Vv Pv h
  have hOrdinary : finitePlacePolynomial v (T * Polynomial.X) = Tv * Polynomial.X := by
    change (T * Polynomial.X).map e = T.map e * Polynomial.X
    rw [Polynomial.map_mul, Polynomial.map_X]
  change radiusDefect 1 (gaussPointMatrixCappedRadius (finitePlacePolynomial v (T * Polynomial.X)) Uv 0).toReal =
    radiusDefect 1 (gaussPointMatrixCappedRadius (finitePlacePolynomial v (T * Polynomial.X)) Vv 0).toReal
  rw [hOrdinary, hGauss]

/-- A nonzero common factor in an ordinary polynomial clearing does not
change its generic defect over the number field. -/
theorem numberFieldConnectionDefect_eq_clearing_mul
    (T S₀ : K[X]) (hT : T ≠ 0) (hS : S₀ ≠ 0) (U : Matrix ι ι K[X]) (v : FinitePlace K) :
    numberFieldConnectionDefect T U v =
      numberFieldConnectionDefect (T * S₀) (S₀ • U) v := by
  let e := finitePlacePadicEmbedding v
  let Tv := finitePlacePolynomial v T
  let Sv := finitePlacePolynomial v S₀
  let Uv := finitePlacePolynomialMatrix v U
  have hTv : Tv ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hT
  have hSv : Sv ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hS
  have hProd : finitePlacePolynomial v (T * S₀) = Tv * Sv := Polynomial.map_mul e
  have hScale : finitePlacePolynomialMatrix v (S₀ • U) = Sv • Uv :=
    Matrix.ext fun _ _ => Polynomial.map_mul e
  have hGauss := gaussPointMatrixCappedRadius_eq_clearing_mul 0 Tv Sv hTv hSv Uv
  change radiusDefect 1 (gaussPointMatrixCappedRadius Tv Uv 0).toReal =
    radiusDefect 1 (gaussPointMatrixCappedRadius (finitePlacePolynomial v (T * S₀))
      (finitePlacePolynomialMatrix v (S₀ • U)) 0).toReal
  rw [hProd, hScale, hGauss]

/-- The generic budget is unchanged after a Laurent basis change followed
by cancellation of a common power of the coordinate. -/
theorem numberFieldConnectionDefect_eq_of_cancelledLaurentEulerGauge
    (S₀ T : K[X]) (hS : S₀ ≠ 0) (hT : T ≠ 0)
    (U₀ W₀ U : Matrix ι ι K[X]) (r : ℕ)
    (hT' : S₀ = Polynomial.X ^ r * T) (hU' : W₀ = (Polynomial.X : K[X]) ^ r • U)
    (P : (Matrix ι ι (LaurentPolynomial K))ˣ)
    (hGauge : Polynomial.toLaurent S₀ • P.val.map finiteLaurentEuler +
      P.val * Polynomial.toLaurent.mapMatrix W₀ = Polynomial.toLaurent.mapMatrix U₀ * P.val)
    (v : FinitePlace K) :
    numberFieldConnectionDefect (S₀ * Polynomial.X) U₀ v =
      numberFieldConnectionDefect (T * Polynomial.X) U v := by
  have hCancel := numberFieldConnectionDefect_eq_clearing_mul (T * Polynomial.X) (Polynomial.X ^ r)
    (mul_ne_zero hT Polynomial.X_ne_zero) (pow_ne_zero _ Polynomial.X_ne_zero) U v
  have hClear : (T * Polynomial.X) * Polynomial.X ^ r = S₀ * Polynomial.X := by
    rw [hT']
    ac_rfl
  rw [hClear, ← hU'] at hCancel
  exact (numberFieldConnectionDefect_eq_of_clearedLaurentEulerGauge S₀ hS U₀ W₀ P hGauge v).trans hCancel.symm

end EValuesFactorization
