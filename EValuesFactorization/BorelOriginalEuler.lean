import EValuesFactorization.TwistedLogFrame
import EValuesFactorization.BorelEulerLogFrame
import EValuesFactorization.BorelFrameRadius
import SameCompanionEulerGaugeConnection
import EValuesFactorization.RationalFourierRegularClearing
import EValuesFactorization.NumberFieldLaurentGaugeDefect
import EValuesFactorization.DiagonalNilpotentSpectrum
import EValuesFactorization.LaurentExponentNormalization

/-! Frobenius matrices for the original Borel companion. -/

noncomputable section

open Filter HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "ι" => Fin (n + 1)
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K

set_option maxHeartbeats 1300000 in
omit [NumberField K] in
private theorem actualBorel_companion_diagonalEulerGauge
    (c : ι → F) (T : K[X]) (U : Matrix ι ι K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] F (U i j) = algebraMap K[X] F T * minimalDerivativeCompanion (n + 1) c i j)
    (hRegular : ∀ j, U (Fin.last n) j ≠ 0 →
      T.natTrailingDegree + j.val ≤ (U (Fin.last n) j).natTrailingDegree + (n + 1)) :
    let D : Matrix ι ι S := Matrix.diagonal fun i => laurentIntegerMonomial (i.val : ℤ)
    let A : Matrix ι ι F := minimalDerivativeCompanion (n + 1) c
    let B := A.map (fun a => ordinaryLaurentExpansion (algebraMap K[X] F X * a))
    D.map laurentEuler + D * B = sameCompanionLaurentEulerMatrix n T U * D := by
  intro D A B
  let x := laurentIntegerMonomial (K := K) (1 : ℤ)
  let s (i : ι) := laurentIntegerMonomial (K := K) (i.val : ℤ)
  let A₀ := A.map ordinaryLaurentExpansion
  have hB (i j : ι) : B i j = x * A₀ i j := by
    change ordinaryLaurentExpansion (algebraMap K[X] F X * A i j) = _
    rw [map_mul, ordinaryLaurentExpansion_polynomial, Polynomial.coe_X, ofPowerSeries_X]
    rfl
  apply Matrix.ext
  intro i j
  have hGauge := congrArg (fun M : Matrix ι ι S => M i j)
    (same_companion_euler_gauge_matrix n c T U hT hClear hRegular)
  change (stage14_laurentAlgebraDerivation (s i) * (1 : Matrix ι ι S) i j + s i * A₀ i j) / s j =
    laurentIntegerMonomial (-1) * sameCompanionLaurentEulerMatrix n T U i j at hGauge
  have h := congrArg (fun z : S => x * z) ((div_eq_iff (laurentIntegerMonomial_ne_zero _)).mp hGauge)
  dsimp only at h
  rw [← mul_assoc, ← mul_assoc, show x * laurentIntegerMonomial (-1) = 1 from by simp [x], one_mul] at h
  change ((Matrix.diagonal s).map laurentEuler + Matrix.diagonal s * B) i j = _
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hB,
    Matrix.diagonal_map (show laurentEuler (0 : S) = 0 from (laurentEulerLinear (k := K)).map_zero)]
  rw [mul_add] at h
  have hE (i j : ι) :
      x * (stage14_laurentAlgebraDerivation (s i) * (1 : Matrix ι ι S) i j) =
        Matrix.diagonal (fun l => laurentEuler (s l)) i j := by
    rw [← mul_assoc]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
      exact (laurentEuler_eq_coordinate_mul_ordinary _).symm
    · rw [Matrix.one_apply_ne hij, mul_zero, Matrix.diagonal_apply_ne _ hij]
  rw [hE] at h
  simpa only [s, x, mul_left_comm] using h

omit [NumberField K] in
private theorem laurentDerivation_matrix_mul (A B : Matrix ι ι S) :
    (A * B).map laurentEuler = A.map laurentEuler * B + A * B.map laurentEuler := by
  ext i j : 1
  change laurentEulerLinear (k := K) (∑ l, A i l * B l j) =
    ∑ l, laurentEuler (A i l) * B l j + ∑ l, A i l * laurentEuler (B l j)
  simp only [map_sum, laurentEulerLinear_apply, laurentEuler_mul, Finset.sum_add_distrib]

set_option maxHeartbeats 1300000 in
/-- The rational Frobenius frame of the regular Euler companion transports
back to the literal original minimal ordinary companion. -/
theorem exists_actualBorel_originalEulerFrobeniusFrame
    (n : ℕ) (c : Fin (n + 1) → F) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X])
    (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] F (U i j) = algebraMap K[X] F T * minimalDerivativeCompanion (n + 1) c i j)
    (hArithmetic : WideE.HasSubfactorialConnectionDenominators T U) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) F := minimalDerivativeCompanion (n + 1) c
    let B := A.map (fun a => ordinaryLaurentExpansion (algebraMap K[X] F X * a))
    ∃ (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) S)ˣ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
      M.charpoly.Splits (RingHom.id K) ∧ (∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) ∧
      V.val.map laurentEuler + V.val * (algebraMap K S).mapMatrix M = B * V.val := by
  intro A B
  have hReg := hArithmetic.reciprocalRegularSingularBounds n c T U hT hClear
  let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U
  have hLower (j : Fin (n + 1)) (hj : U (Fin.last n) j ≠ 0) :
      T.natTrailingDegree + j.val ≤ (U (Fin.last n) j).natTrailingDegree + (n + 1) := by
    have hLast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    have hP : p j.castSucc ≠ 0 := by
      simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, hLast, neg_ne_zero] using hj
    simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, Fin.lastCases_last, hLast,
      natTrailingDegree_neg, Fin.coe_castSucc] using hReg j.castSucc hP
  let A := sameCompanionLaurentEulerMatrix n T U
  obtain ⟨a, Y, hDet, hY⟩ := exists_actualBorelEulerLogFrame n c T U hT hClear hArithmetic
  have hFrame i j : twistedLogPolynomialEuler (a j : K) (Y i j) =
      ((Polynomial.C : S →+* S[X]).mapMatrix A * Y) i j := hY i j
  obtain ⟨W, N, hN, hComm, hEq⟩ := exists_laurentEuler_of_rationalFrobeniusFrame A a Y hDet hFrame
  let M := Matrix.diagonal (fun j => ((Int.fract (a j) : ℚ) : K)) + N
  have ⟨hSplit, hRat⟩ := diagonal_add_nilpotent_split_rational_spectrum
    (fun j => Int.fract (a j)) N hN hComm
  let η := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := Fin (n + 1))
  let D := Units.map η.toMonoidHom (laurentExponentShift (K := K) fun i => (i.val : ℤ))
  let V := D⁻¹ * W
  have hD : D.val = Matrix.diagonal fun i => laurentIntegerMonomial (i.val : ℤ) :=
    laurentExponentShift_series _
  have hGauge : D.val.map laurentEuler + D.val * B = A * D.val := by
    rw [hD]
    exact actualBorel_companion_diagonalEulerGauge c T U hT hClear hLower
  have hDV : D.val * V.val = W.val := D.mul_inv_cancel_left W.val
  refine ⟨V, M, hSplit, hRat, D.isUnit.mul_left_cancel ?_⟩
  change D.val * (V.val.map laurentEuler + V.val * (algebraMap K S).mapMatrix M) = D.val * (B * V.val)
  have h := laurentDerivation_matrix_mul D.val V.val
  rw [hDV, eq_sub_of_add_eq hEq, eq_sub_of_add_eq hGauge] at h
  have h' := eq_sub_of_add_eq' h.symm
  rw [mul_add, h', ← hDV]
  simp only [mul_assoc, sub_mul, sub_sub]
  abel

end EValuesFactorization
