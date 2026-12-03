import EValuesFactorization.BorelConnectionTranslation
import ReciprocalArrayFieldMap

/-! The exact selected Borel companion is regular singular at every finite point. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped nonZeroDivisors

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] {r : ℕ}

/-- The same polynomial denominators clear the base-changed divided connection. -/
theorem hasSubfactorialConnectionDenominators_mapCoeff (f : K →+* L)
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (h : HasSubfactorialConnectionDenominators T U) :
    HasSubfactorialConnectionDenominators (T.map f) (U.map (Polynomial.map f)) := by
  intro ε hε
  obtain ⟨C, hC, hBound⟩ := h ε hε
  refine ⟨C, hC, fun s => ?_⟩
  obtain ⟨d, hd, hdb, hInt⟩ := hBound s
  refine ⟨d, hd, hdb, fun m hm i j l => ?_⟩
  rw [← dividedPolynomialConnectionSequence_mapCoeff, Polynomial.coeff_map, ← map_natCast f, ← map_mul]
  exact map_isIntegral_int f (hInt m hm i j l)

/-- Translate a number-field polynomial to a finite point in a coefficient extension. -/
def borelAtFinitePoint (f : K →+* L) (a : L) : K[X] →+* L[X] :=
  (borelTranslate a).comp (Polynomial.mapRingHom f)

omit [NumberField K] [NumberField L] in
private theorem borelAtFinitePoint_injective (f : K →+* L) (a : L) :
    Function.Injective (borelAtFinitePoint f a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change ((p.map f).comp (X + C a)) = 0 at hp
  exact (Polynomial.map_eq_zero_iff f.injective).mp (Polynomial.comp_X_add_C_eq_zero_iff.mp hp)

omit [NumberField K] [NumberField L] in
/-- Moving the base point or the coefficient field preserves each member
of the same cleared scalar tuple. -/
theorem sameCompanionScalarTuple_mapRingHom (φ : K[X] →+* L[X])
    (n : ℕ) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (i : Fin (n + 2)) :
    φ (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i) =
      sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) (φ T) (U.map φ) i := by
  cases i using Fin.lastCases <;> simp [sameCompanionScalarTuple]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The literal translated coefficient tuple is again a companion
clearing with its full subfactorial denominator estimate. -/
theorem borelCompanion_atFinitePoint_clearing (f : K →+* L) (a : L) (n : ℕ)
    (c : Fin (n + 1) → RatFunc K) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X])
    (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * minimalDerivativeCompanion (n + 1) c i j)
    (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let e := borelAtFinitePoint f a
    ∃ c' : Fin (n + 1) → RatFunc L, e T ≠ 0 ∧
      (∀ i j, algebraMap L[X] (RatFunc L) ((U.map e) i j) = algebraMap L[X] (RatFunc L) (e T) *
        minimalDerivativeCompanion (n + 1) c' i j) ∧
      HasSubfactorialConnectionDenominators (e T) (U.map e) := by
  let e := borelAtFinitePoint f a
  have he : Function.Injective e := borelAtFinitePoint_injective f a
  have he₀ : K[X]⁰ ≤ L[X]⁰.comap e := by
    intro p hp
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa only [map_zero] using he.ne (nonZeroDivisors.ne_zero hp))
  let ψ := RatFunc.mapRingHom e he₀
  have hPoly (p : K[X]) : ψ (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (e p) := by
    have h := RatFunc.map_apply_div e he₀ p 1
    simpa only [map_one, div_one] using h
  have hComp (i j : Fin (n + 1)) :
      ψ (minimalDerivativeCompanion (n + 1) c i j) = minimalDerivativeCompanion (n + 1) (ψ ∘ c) i j := by
    unfold minimalDerivativeCompanion
    split_ifs <;> simp
  have hClear' (i j : Fin (n + 1)) : algebraMap L[X] (RatFunc L) ((U.map e) i j) =
      algebraMap L[X] (RatFunc L) (e T) * minimalDerivativeCompanion (n + 1) (ψ ∘ c) i j := by
    rw [Matrix.map_apply, ← hPoly, hClear, map_mul, hPoly, hComp]
  have hArithmetic' : HasSubfactorialConnectionDenominators (e T) (U.map e) :=
    hasSubfactorialConnectionDenominators_borelTranslate a (T.map f) (U.map (Polynomial.map f))
      (hasSubfactorialConnectionDenominators_mapCoeff f T U hArithmetic)
  have hT' : e T ≠ 0 := by simpa only [map_zero] using he.ne hT
  exact ⟨ψ ∘ c, hT', hClear', hArithmetic'⟩

/-- The local valuation test at a finite point uses the literal translated
scalar coefficients of the selected companion and its original clearing. -/
theorem borelCompanion_regularAtFinitePoint (f : K →+* L) (a : L) (n : ℕ)
    (c : Fin (n + 1) → RatFunc K) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X])
    (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * minimalDerivativeCompanion (n + 1) c i j)
    (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    ReciprocalRegularSingularBounds (n + 1)
      (fun i => borelAtFinitePoint f a (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i)) := by
  let e := borelAtFinitePoint f a
  obtain ⟨c', hT', hClear', hArithmetic'⟩ := borelCompanion_atFinitePoint_clearing f a n c T U hT hClear hArithmetic
  have h := hArithmetic'.reciprocalRegularSingularBounds n c' (e T) (U.map e) hT' hClear'
  simpa only [sameCompanionScalarTuple_mapRingHom] using h

end EValuesFactorization
