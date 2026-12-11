import EValuesFactorization.RankedFourierDualPrefactor
import EValuesFactorization.RankedFourierKummerSource
import EValuesFactorization.RationalFourierDualRank
import EValuesFactorization.FourierRadiusCommonBudget
import EValuesFactorization.NumberFieldLaurentExceptional
import EValuesFactorization.DiagonalNilpotentSpectrum

/-! Arithmetic of an original Laurent prefactor and its inverse from the two
formal gauges of its connection. -/

noncomputable section

open Filter HahnSeries NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial ENNReal Asymptotics Classical

namespace EValuesFactorization

variable {K b : Type} [Field K] [NumberField K] [Fintype b] {d : ℕ}

local notation "I" => Fin (d + 1)
local notation "S" => LaurentSeries K
local notation "κ" => WideE.AlgebraicComplex
local notation "C₀" => (HahnSeries.C : K →+* S)

local instance arithmeticLaurentNormalFormsCharZero : CharZero S :=
  charZero_of_injective_algebraMap (algebraMap K S).injective

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 185000 in
/-- The strict and broad radius bounds realize the original prefactor and
its inverse. The same Kummer shift computes the Fourier ranks for the
connection and its dual from the formal gauges at zero and infinity. -/
theorem laurentPrefactor_and_inverse_realization_of_formalGauges
    (A : Matrix I I (LaurentPolynomial K)) (a : b → ℚ) (classOf : I → b)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (p : Matrix I I S[X]) (Y H₀ Hinf : (Matrix I I S)ˣ)
    (N Minf : Matrix I I K) (Rinf : Matrix I I S)
    (hN : IsNilpotent N) (hComm : Commute N (Matrix.diagonal fun j => (a (classOf j) : K)))
    (hFrame : p = Y.val.map Polynomial.C * finiteLogMatrixExponential ((C₀).mapMatrix N))
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * A.map (laurentPolynomialToSeries (k := K)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : K) •
        (C₀).mapMatrix (Matrix.diagonal (fun j => (a (classOf j) : K)) + N)) * H₀.val)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val)
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (e : K →ₐ[ℚ] κ) (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞)
    (hPos : ∀ v ∉ bad, 0 < R v)
    (hRadius : ∀ v ∉ bad, R v ≤ min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) :
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
    ((∃ Z, ∀ q, budget q ≤ Z) →
      ∀ i j, ∃ u v : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) ∧
    ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
      ∀ i j, ∃ u v : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) := by
  obtain ⟨c, hShift, hDistinct', hRank, hSource'⟩ :=
    exists_ranked_kummerTwistedSourceFrame A a classOf hDistinct p H₀ Hinf N Minf Rinf
      hN hComm hRinf hG₀ hGinf hSource
  let A' := fourierKummerTwist (c : K) A
  let M := Matrix.diagonal (fun j => (a (classOf j) : K)) + N
  obtain ⟨Rinf', hRinf', hOrigin, hInfinity⟩ :=
    kummerTwisted_formalGauges A H₀ Hinf M Minf Rinf (c : K) hRinf hG₀ hGinf
  have hResidue (r : ℤ) : IsUnit (Matrix.scalar I (r : K) + (M + Matrix.scalar I (c : K))) := by
    apply isUnit_kummerShiftedResidue _ N hN hComm (c : K) _ r
    intro j z
    exact_mod_cast hShift (classOf j) z
  let frame : RankedFourierLaurentLogFrame K b d :=
    ⟨A', hRank, classOf, fun j => a j + c, hDistinct', hShift, p, Y, N, hN, hFrame, hSource'⟩
  obtain ⟨dual, _, _, _, hDual⟩ := exists_rankedFourierLaurentLogFrame_inverseTranspose frame
    (rationalFourier_finrank_of_dualFormalGauges A' H₀ Hinf (M + Matrix.scalar I (c : K))
      Minf Rinf' hResidue hRinf' hOrigin hInfinity)
  have hY := rationalFourierPrefactor_realization_of_radiusBudget
    A' hRank classOf (fun j => a j + c) hDistinct' hShift p Y N hN hFrame hSource'
    e bad R hPos (fun v hv => (hRadius v hv).trans (min_le_left _ _))
  have hYinv := rationalFourierPrefactor_realization_of_radiusBudget
    dual.connection dual.rank dual.classOf dual.exponent dual.distinctExponents dual.nonintegerExponents
    dual.logFrame dual.prefactor dual.logGenerator dual.nilpotentGenerator dual.logFactorization
    dual.sourceEquation e bad R hPos (fun v hv =>
      ((hRadius v hv).trans_eq
        (finitePlace_min_laurentRadii_eq_of_inverseTranspose v Y dual.prefactor hDual).symm).trans
          (min_le_left _ _))
  constructor
  · intro h i j
    obtain ⟨u, hu⟩ := hY.1 h i j
    obtain ⟨v, hv⟩ := hYinv.1 h j i
    exact ⟨u, v, hu, by simpa only [hDual, Matrix.transpose_apply] using hv⟩
  · intro h i j
    obtain ⟨u, hu⟩ := hY.2 h i j
    obtain ⟨v, hv⟩ := hYinv.2 h j i
    exact ⟨u.val, v.val, hu, by simpa only [hDual, Matrix.transpose_apply] using hv⟩

omit [Fintype b] in
private theorem RankedFourierLaurentLogFrame.logModes
    (frame : RankedFourierLaurentLogFrame K b d) :
    ∀ n : ℕ, frame.logFrame.map (fun f => f.coeff n) =
      frame.prefactor.val * (C₀).mapMatrix ((n.factorial : K)⁻¹ • frame.logGenerator ^ n) := by
  intro n
  rw [frame.logFactorization]
  exact sourceLogFrame_coeff_of_finiteLogMatrixExponential
    frame.prefactor.val frame.logGenerator frame.nilpotentGenerator n

set_option maxHeartbeats 1500000 in
omit [Fintype b] in
/-- The rational spectrum of the origin residue gives positive radii of
the original Laurent prefactor and its inverse at every finite place. -/
theorem RankedFourierLaurentLogFrame.commonRadius_pos
    (frame : RankedFourierLaurentLogFrame K b d)
    (hSplit : (Matrix.diagonal (fun j => (frame.exponent (frame.classOf j) : K)) +
      frame.logGenerator).charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ (Matrix.diagonal (fun j => (frame.exponent (frame.classOf j) : K)) +
      frame.logGenerator).charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (v : FinitePlace K) :
    0 < min (matrixLaurentRadius (finitePlaceLaurentUnit v frame.prefactor).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v frame.prefactor)⁻¹).val) := by
  have hZero : frame.prefactor.val = frame.logFrame.map (fun f => f.coeff 0) := by
    symm
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero, map_one, mul_one] using frame.logModes 0
  have hOne : frame.logFrame.map (fun f => f.coeff 1) =
      frame.prefactor.val * (C₀).mapMatrix frame.logGenerator := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] using frame.logModes 1
  have hEuler := rationalFourierSourcePrefactor_laurentEuler frame.connection
    (fun j => (frame.exponent (frame.classOf j) : K)) frame.logFrame
    frame.sourceEquation frame.prefactor.val hZero frame.logGenerator hOne
  have hPos := finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler_of_laurentNumerator
    v 1 _ (by simp) frame.prefactor _ (by simpa only [map_one, one_smul] using hEuler) hSplit hRat
  exact (ENNReal.toReal_pos_iff.mp hPos).1.trans_le (min_le_right _ _)

omit [Fintype b] in
/-- The origin log generator in a Levelt block has positive common
prefactor radius, including at the places dividing the exponent denominators. -/
theorem RankedFourierLaurentLogFrame.commonRadius_pos_of_commute
    (frame : RankedFourierLaurentLogFrame K b d)
    (hComm : Commute frame.logGenerator
      (Matrix.diagonal fun j => (frame.exponent (frame.classOf j) : K)))
    (v : FinitePlace K) :
    0 < min (matrixLaurentRadius (finitePlaceLaurentUnit v frame.prefactor).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v frame.prefactor)⁻¹).val) := by
  obtain ⟨hSplit, hRat⟩ := diagonal_add_nilpotent_split_rational_spectrum
    (frame.exponent ∘ frame.classOf) frame.logGenerator frame.nilpotentGenerator hComm
  exact frame.commonRadius_pos hSplit hRat v

set_option maxHeartbeats 1500000 in
/-- Arithmetic realization of a Laurent prefactor in a ranked Fourier
frame implies the strict or broad bound for its common radius with its
inverse when those radii are positive at every finite place. -/
theorem RankedFourierLaurentLogFrame.radiusBudget_of_realization
    (frame : RankedFourierLaurentLogFrame K b d) (e : K →ₐ[ℚ] κ)
    (hPos : ∀ v : FinitePlace K, 0 <
      min (matrixLaurentRadius (finitePlaceLaurentUnit v frame.prefactor).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v frame.prefactor)⁻¹).val)) :
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
        (min (matrixLaurentRadius (finitePlaceLaurentUnit v frame.prefactor).val)
          (matrixLaurentRadius ((finitePlaceLaurentUnit v frame.prefactor)⁻¹).val))
    ((∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (frame.prefactor.val i j)) →
      ∃ Z, ∀ q, budget q ≤ Z) ∧
    ((∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (frame.prefactor.val i j)) →
      budget =o[atTop] fun n => Real.log (n : ℝ)) := by
  let M (n : ℕ) := (n.factorial : K)⁻¹ • frame.logGenerator ^ n
  have hModes (n : ℕ) : frame.logFrame.map (fun f => f.coeff n) =
      frame.prefactor.val * (C₀).mapMatrix (M n) := frame.logModes n
  have hZero : frame.prefactor.val = frame.logFrame.map (fun f => f.coeff 0) := by
    symm
    simpa only [M, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero, map_one, mul_one] using hModes 0
  have hOne : frame.logFrame.map (fun f => f.coeff 1) =
      frame.prefactor.val * (C₀).mapMatrix frame.logGenerator := by
    simpa only [M, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] using hModes 1
  obtain ⟨_, _, _, bad, R, _, _, _, hR, hRadius, _, _, _, hBudget⟩ :=
    exists_rationalFourierLaurentMatrixRadiusBudget frame.connection frame.rank frame.classOf
      frame.exponent frame.distinctExponents frame.nonintegerExponents frame.logFrame
      frame.sourceEquation frame.prefactor hZero frame.logGenerator hOne
  have hActual := fourierOrdinaryRadiusDefectBudget_of_le_radius
    (finitePlacesUpTo (numberFieldPrimeFiber K)) bad
    (fun v => padicFactorialRadius (finitePlaceRationalPrime v)) R _ (fun v => (hR v).1) hPos hRadius
  have hModeArithmetic := rationalFourierSource_shiftedModeArithmetic_of_actualPrefactor
    e.toRingHom frame.prefactor.val frame.logFrame M hModes
  have hRowArithmetic := rationalFourierSourceArithmetic_rows_of_shiftedModes e.toRingHom frame.logFrame
  obtain ⟨hStrict, hWide⟩ := hBudget e
  exact ⟨fun h => hActual.1 (hStrict (hRowArithmetic.1 (hModeArithmetic.1 h))),
    fun h => hActual.2 (hWide (hRowArithmetic.2 (hModeArithmetic.2 h)))⟩

end EValuesFactorization
