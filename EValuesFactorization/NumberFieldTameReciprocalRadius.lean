import EValuesFactorization.GenericTameReciprocalPullback
import EValuesFactorization.NumberFieldReciprocalRadius

/-! Equality of the old and ramified Fourier defects away from the ramification degree. -/

noncomputable section

open NumberField Polynomial StrictEUnit
open scoped Matrix NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

set_option maxHeartbeats 1300000 in
/-- At a tame finite place the original Fourier clearing and the ordinary
clearing of the reciprocal Euler matrix have the same generic defect. -/
theorem finitePlace_rationalFourierEuler_defect_eq_of_tame
    (v : FinitePlace K) (m : ℕ) (hm : m ≠ 0) (hTame : ¬ finitePlaceRationalPrime v ∣ m)
    (B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hOriginal : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * B i j)
    (hEuler : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) =
      algebraMap K[X] (RatFunc K) S * ((m : K) • rationalFourierEulerMatrix m hm B) i j) :
    numberFieldConnectionDefect T U v = numberFieldConnectionDefect (S * X) V v := by
  refine le_antisymm ?_ (finitePlace_rationalFourierEuler_defect_le v m hm B T S hT hS U V hOriginal hEuler)
  let L := FinitePlacePadicCompletion v
  let f := finitePlacePadicEmbedding v
  let e := algebraMap L[X] (RatFunc L)
  let σ := rationalFourierReciprocal (K := L) m hm
  let T' := finitePlacePolynomial v T
  let S' := finitePlacePolynomial v S
  let U' := finitePlacePolynomialMatrix v U
  let V' := finitePlacePolynomialMatrix v V
  have hT' : T' ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hT
  have hS' : S' ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hS
  have hLink (i j : Fin d) : e (V' i j) * σ (e T') =
      e (S' * X) * stage14_rationalOrdinaryDerivation (σ RatFunc.X) * σ (e (U' i j)) :=
    cross_reciprocalEulerClearing_after_map f m hm B T S U V hOriginal hEuler i j
  have hRad := gaussPointMatrixCappedRadius_ge_of_tame_reciprocalPowerPullback
    (finitePlaceRationalPrime v) m hTame σ (rationalFourierReciprocal_X m hm)
    T' (S' * X) hT' (mul_ne_zero hS' X_ne_zero) U' V' hLink
  have hTop : gaussPointMatrixCappedRadius T' U' 0 ≠ ⊤ := by
    unfold gaussPointMatrixCappedRadius
    exact ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hDefect := radiusDefect_antitone (π := 1) zero_lt_one
    (gaussPointMatrixCappedRadius_toReal_pos_padic (finitePlaceRationalPrime v)
      (S' * X) (mul_ne_zero hS' X_ne_zero) V' 0) (ENNReal.toReal_mono hTop hRad)
  simpa only [numberFieldConnectionDefect, numberFieldConnectionGenericRadius, T', S', U', V',
    finitePlacePolynomial, Polynomial.map_mul, Polynomial.map_X] using hDefect

/-- Away from finitely many places, the Fourier defect is unchanged in the
reciprocal ramified coordinate. -/
theorem exists_finitePlace_rationalFourierEuler_defect_eq
    (m : ℕ) (hm : m ≠ 0) (B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hOriginal : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * B i j)
    (hEuler : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) =
      algebraMap K[X] (RatFunc K) S * ((m : K) • rationalFourierEulerMatrix m hm B) i j) :
    ∃ exceptional : Finset (FinitePlace K), ∀ v ∉ exceptional,
      numberFieldConnectionDefect T U v = numberFieldConnectionDefect (S * X) V v := by
  classical
  refine ⟨finitePlacesUpTo (numberFieldPrimeFiber K) m, fun v hv =>
    finitePlace_rationalFourierEuler_defect_eq_of_tame v m hm ?_ B T S hT hS U V hOriginal hEuler⟩
  intro hDvd
  have hLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hDvd
  have hPrime : finitePlaceRationalPrime v ∈ rationalPrimesUpTo m :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hLe), finitePlaceRationalPrime_prime v⟩
  have hFiber := (mem_numberFieldPrimeFiber_iff (finitePlaceRationalPrime v) v).mpr rfl
  exact hv (Finset.mem_biUnion.mpr ⟨finitePlaceRationalPrime v, hPrime, hFiber⟩)

end EValuesFactorization
