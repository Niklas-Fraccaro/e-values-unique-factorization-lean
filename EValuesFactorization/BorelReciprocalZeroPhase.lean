import EValuesFactorization.BorelCompanionCommonClearingIndicial
import EValuesFactorization.ReciprocalCompanionGaugeInverse
import EValuesFactorization.LaurentGaugeConnectionArithmetic

/-! The selected reciprocal companion is regular singular at its zero phase. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

local notation "F" => RatFunc K
local notation "e" => (algebraMap K[X] F)
local notation "z" => (RatFunc.X : F)
local notation "σ" => (rationalFourierReciprocal (K := K) 1 one_ne_zero)
local notation "g" => Polynomial.mapRingHom (algebraMap ℤ K)
local notation "δ" => (stage14_rationalOrdinaryDerivation : Derivation K F F)

local instance (priority := 2500) reciprocalZeroPhaseSelfModule : Module F F := Semiring.toModule
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- From the original arithmetic companion, the actual reciprocal scalar
tuple has a Fuchs zero phase and its phase symbol has only rational roots. -/
theorem borelCompanion_rawReciprocalPhase_at_zero (n : ℕ) (c : Fin (n + 1) → F)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, e (U i j) = e T * minimalDerivativeCompanion (n + 1) c i j)
    (hTInt : ∀ l, IsIntegral ℤ (T.coeff l)) (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let r := n + 1
    let p := sameCompanionScalarTuple r (Nat.succ_pos n) T U
    let b (i : Fin (r + 1)) := reciprocalSourcePolynomial r (reciprocalCommonDegree r p) p i.val
    let m := (b (Fin.last r)).natTrailingDegree
    let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b)
    b (Fin.last r) ≠ 0 ∧ ReciprocalRegularSingularBounds r b ∧ J.natDegree = m ∧
      ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : K) = x := by
  classical
  let r := n + 1
  let p := sameCompanionScalarTuple r (Nat.succ_pos n) T U
  let d := reciprocalCommonDegree r p
  let b (i : Fin (r + 1)) := reciprocalSourcePolynomial r d p i.val
  let m := (b (Fin.last r)).natTrailingDegree
  let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b)
  have hTop : p (Fin.last r) ≠ 0 := by simpa only [p, sameCompanionScalarTuple, Fin.lastCases_last] using hT
  have hBTop : b (Fin.last r) ≠ 0 := reciprocalSourcePolynomial_top_ne_zero r d p hTop
  have hCoeff (j : Fin r) : e (p j.castSucc) = -e (p (Fin.last r)) * c j := by
    have hLast : (⟨r - 1, by omega⟩ : Fin r) = Fin.last n := by ext; simp [r]
    have hC := hClear (Fin.last n) j
    simp only [minimalDerivativeCompanion, Fin.val_last, lt_self_iff_false, if_false] at hC
    simp only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, Fin.lastCases_last, hLast, map_neg, hC, neg_mul]
  let D := max T.natDegree (Finset.univ.sup (fun ij : Fin r × Fin r => (U ij.1 ij.2).natDegree))
  have hTD : T.natDegree ≤ D := le_max_left _ _
  have hUD (i j : Fin r) : (U i j).natDegree ≤ D :=
    (Finset.le_sup (f := fun ij : Fin r × Fin r => (U ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))).trans
      (le_max_right _ _)
  let T₁ := X * T.reflect (D + 1)
  let U₁ : Matrix (Fin r) (Fin r) K[X] := fun i j => -(U i j).reflect D
  let A := Matrix.of (minimalDerivativeCompanion r c)
  let A₁ : Matrix (Fin r) (Fin r) F := (-(σ z) ^ 2) • A.map σ
  let c₂ := reciprocalCompanionCoefficients r p
  let A₂ := Matrix.of (minimalDerivativeCompanion r c₂)
  have hT₁ : T₁ ≠ 0 := mul_ne_zero X_ne_zero (reflect_eq_zero_iff.not.mpr hT)
  have hClear₁ : ∀ i j, e (U₁ i j) = e T₁ * A₁ i j :=
    borelReciprocalConnection_clearing T U A D hTD hUD hClear
  have hArithmetic₁ : HasSubfactorialConnectionDenominators T₁ U₁ :=
    hasSubfactorialConnectionDenominators_borelReciprocal T U D hT hTD hUD hTInt hArithmetic
  obtain ⟨N, Qnum, Pnum, hQ, hQP, hPQ⟩ := exists_reciprocalCompanionJetGauge_integerInverse (K := K) r
  let Q := (reciprocalCompanionJetGauge r : Matrix (Fin r) (Fin r) K[X]).map e
  let P := Pnum.map (fun p => e (g p) / z ^ N)
  have hQmap : Qnum.map ((e : K[X] →+* F).comp g) = Q := by
    apply Matrix.ext
    intro i j
    exact congrArg e (congrArg (fun M : Matrix (Fin r) (Fin r) K[X] => M i j) hQ)
  have hGauge : matrixDerivative δ P + P * A₁ = A₂ * P :=
    matrixGauge_inverse_equation δ A₁ A₂ P Q hPQ hQP (reciprocalCompanionJetGauge_equation n p hTop c hCoeff)
  let H := X ^ (N + 1) * T₁
  let T₂ := H * b (Fin.last r)
  let U₂ : Matrix (Fin r) (Fin r) K[X] := fun i j =>
    if i.val + 1 < r then (if j.val = i.val + 1 then T₂ else 0) else -(H * b j.castSucc)
  have hH : H ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hT₁
  have hT₂ : T₂ ≠ 0 := mul_ne_zero hH hBTop
  have hRatBTop : e (b (Fin.last r)) ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne hBTop
  have hClear₂ (i j : Fin r) : e (U₂ i j) = e T₂ * A₂ i j := by
    by_cases hi : i.val + 1 < r
    · simp only [U₂, A₂, Matrix.of_apply, minimalDerivativeCompanion, if_pos hi]
      split_ifs <;> simp
    · simp only [U₂, A₂, Matrix.of_apply, minimalDerivativeCompanion, if_neg hi]
      change e (-(H * b j.castSucc)) = e (H * b (Fin.last r)) * (-e (b j.castSucc) / e (b (Fin.last r)))
      rw [map_neg, map_mul, map_mul]
      field_simp [hRatBTop]
      simp only [H, map_mul, map_pow, RatFunc.algebraMap_X]
      ring
  have hMul (A B : K[X]) (hA : ∀ l, IsIntegral ℤ (A.coeff l)) (hB : ∀ l, IsIntegral ℤ (B.coeff l))
      (l : ℕ) : IsIntegral ℤ ((A * B).coeff l) := by
    simpa only [one_mul] using isIntegral_coeff_mul_of_integral_prefix A B 1 hA (by simpa only [one_mul]) l
  have hX (l : ℕ) : IsIntegral ℤ ((X : K[X]).coeff l) := by
    rw [coeff_X]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  have hT₁Int : ∀ l, IsIntegral ℤ (T₁.coeff l) := hMul X _ hX (fun l => by rw [coeff_reflect]; exact hTInt _)
  have hBInt : ∀ l, IsIntegral ℤ ((b (Fin.last r)).coeff l) := by
    intro l
    change IsIntegral ℤ ((reciprocalSourcePolynomial r d p r).coeff l)
    rw [reciprocalSourcePolynomial_top]
    apply hMul
    · intro k
      rw [coeff_reflect]
      simpa only [p, sameCompanionScalarTuple, Fin.lastCases_last] using hTInt ((revAt d) k)
    · intro k
      rw [coeff_C_mul]
      exact (isIntegral_one.neg.pow r).mul (isIntegral_coeff_pow_of_integral X hX _ k)
  have hArithmetic₂ : HasSubfactorialConnectionDenominators T₂ U₂ :=
    hasSubfactorialConnectionDenominators_laurentGauge T₁ (b (Fin.last r)) U₁ U₂ A₁ A₂ N Pnum Qnum
      hT₁ hBTop hClear₁ hClear₂ (by rw [hQmap]; exact hPQ) hGauge hT₁Int hBInt hArithmetic₁
  have hTuple : sameCompanionScalarTuple r (Nat.succ_pos n) T₂ U₂ = fun j => H * b j := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [sameCompanionScalarTuple, Fin.lastCases_last, T₂]
    | cast j =>
      have hLast : (⟨r - 1, by omega⟩ : Fin r) = Fin.last n := by ext; simp [r]
      simp [sameCompanionScalarTuple, hLast, U₂, r]
  exact ⟨hBTop, borelCompanion_phaseIndicial_of_common_clearing n b hBTop H hH c₂ T₂ U₂ hT₂
    hClear₂ hArithmetic₂ hTuple⟩

end EValuesFactorization
