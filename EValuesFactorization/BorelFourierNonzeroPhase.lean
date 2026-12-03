import EValuesFactorization.BorelReciprocalPhaseIndicial
import EValuesFactorization.InverseFourierPhaseFrobenius

/-! Actual nonzero-phase Frobenius amplitudes of the selected Borel companion. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix LaurentSeries

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- In the actual Fourier convention, the nonzero center `a` contributes
the phase `−a`. Its local amplitude uses this exact reflected tuple. -/
def borelActualFourierPhaseTuple {L : Type*} [Field L] (r : ℕ) (p : Fin (r + 1) → L[X])
    (a : L) : Fin (r + 1) → L[X] :=
  ordinaryReflectionTuple r (borelReciprocalPhaseTuple r p a)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- From the original selected arithmetic companion, the actual reciprocal
tuple at a nonzero phase has rational seed exponents and literal solutions
of its local inverse Fourier action. The reflection fixes the actual sign. -/
theorem borelCompanion_nonzeroFourierPhase_seeds
    (f : K →+* L) (a : L) (ha : a ≠ 0) (n : ℕ) (c : Fin (n + 1) → RatFunc K)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j) (hArithmetic : HasSubfactorialConnectionDenominators T U) (d : ℕ)
    (hDegree : ∀ j, (borelActualFourierPhaseTuple (n + 1)
      (fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map f) a j).natDegree ≤ d) :
    let b := borelActualFourierPhaseTuple (n + 1)
      (fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map f) a
    let m := (b (Fin.last (n + 1))).natTrailingDegree
    let S := inverseFourierPhaseEulerSymbols (n + 1) m d b
    (S 0).natDegree = m ∧ ∀ i : frobeniusRootSeedIndex (S 0),
      (∃ q : ℚ, (q : L) = frobeniusRootSeedExponent (S 0) i) ∧
      inverseFourierPhaseLogAction (n + 1) b (frobeniusRootSeedExponent (S 0) i)
        (inverseFourierPhaseFrobeniusAmplitude (n + 1) m d b i) = 0 := by
  let r := n + 1
  let p := fun i => (sameCompanionScalarTuple r (Nat.succ_pos n) T U i).map f
  let b₀ := borelReciprocalPhaseTuple r p a
  let b := ordinaryReflectionTuple r b₀
  let m := (b (Fin.last r)).natTrailingDegree
  let S := inverseFourierPhaseEulerSymbols r m d b
  let J := inverseFourierPhaseIndicial r m (fun j => (b j).coeff (m + j.val - r))
  let m₀ := (b₀ (Fin.last r)).natTrailingDegree
  let J₀ := inverseFourierPhaseIndicial r m₀ (borelLocalFaceCoefficients r b₀)
  have hm : m = m₀ := ordinaryReflectionTuple_natTrailingDegree r b₀ (Fin.last r)
  obtain ⟨hTop₀, hReg₀, hDegree₀, hRat₀⟩ :=
    borelCompanion_reciprocalPhase_at_ne_zero f a ha n c T U hT hClear hArithmetic
  have hReg : ReciprocalRegularSingularBounds r b :=
    ((ordinaryReflectionTuple_last_and_valuation_iff r b₀).mpr ⟨hTop₀, hReg₀⟩).2
  have hJ : J = C ((-1 : L) ^ (m₀ + r)) * J₀ := by
    change inverseFourierPhaseIndicial r m (fun j => (ordinaryReflectionTuple r b₀ j).coeff (m + j.val - r)) = _
    rw [hm]
    exact inverseFourierPhaseIndicial_ordinaryReflection r b₀
  have hu : (-1 : L) ^ (m₀ + r) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hRat : ∀ y, J.eval y = 0 → ∃ q : ℚ, (q : L) = y := by
    intro y hy
    rw [hJ, eval_mul, eval_C] at hy
    exact hRat₀ y ((mul_eq_zero.mp hy).resolve_left hu)
  change (S 0).natDegree = m ∧ ∀ i : frobeniusRootSeedIndex (S 0), _
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · have hSymbol : S 0 = J.comp (-X) := inverseFourierPhaseEulerSymbols_zero r d b hDegree hReg
    rw [hSymbol, natDegree_comp, natDegree_neg, natDegree_X, mul_one, hJ, natDegree_C_mul hu, hm]
    exact hDegree₀
  · exact inverseFourierPhaseFrobeniusSeed_rational r d b hDegree hReg hRat i
  · exact inverseFourierPhaseFrobeniusAmplitude_equation r d b hDegree hReg i

end EValuesFactorization
