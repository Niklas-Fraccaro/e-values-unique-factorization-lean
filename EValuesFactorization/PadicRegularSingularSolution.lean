import EValuesFactorization.PadicMonomialSolution
import EValuesFactorization.PadicNilpotentSolution
import EValuesFactorization.MatrixSpectralProjectors

/-! The normalized translated exponential of a scalar plus nilpotent residue. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype ι] [DecidableEq ι]

/-- A scalar plus nilpotent residue with p-integral scalar has a normalized
fundamental matrix on the open disk of radius equal to the norm of the center. -/
theorem exists_padicRegularSingularSolution_of_scalar_add_nilpotent
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] (a : ℤ_[p]) {t : K} (ht : t ≠ 0)
    {N : Matrix ι ι K} {d : ℕ} (hN : N ^ (d + 1) = 0) :
    ∃ W : Matrix ι ι K⟦X⟧,
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      (‖t‖₊ : ℝ≥0∞) ≤ matrixPowerSeriesRadius W ∧
      (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative W =
        (PowerSeries.C K).mapMatrix (N + (algebraMap ℤ_[p] K a) • 1) * W := by
  let g := padicMonomialSolution a t
  let F := translatedNilpotentSolution t N d
  let q := PowerSeries.C K t + PowerSeries.X
  let c := PowerSeries.C K
  let a₀ := algebraMap ℤ_[p] K a
  refine ⟨g • F, ?_, ?_, ?_⟩
  · have hMap : (PowerSeries.constantCoeff K).mapMatrix (g • F) =
        PowerSeries.constantCoeff K g • (PowerSeries.constantCoeff K).mapMatrix F :=
      Matrix.map_smul' (PowerSeries.constantCoeff K) g F
        (PowerSeries.constantCoeff K).map_mul
    rw [hMap, show PowerSeries.constantCoeff K g = 1 from constantCoeff_padicMonomialSolution a t,
      show (PowerSeries.constantCoeff K).mapMatrix F = 1 from
        constantCoeff_translatedNilpotentSolution t N d, one_smul]
  · refine le_iInf fun i => le_iInf fun j => ?_
    change (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (g * F i j)
    exact (le_min (le_powerSeriesRadius_padicMonomialSolution a ht)
      ((le_matrixPowerSeriesRadius_translatedNilpotentSolution p ht N d).trans
        (matrixPowerSeriesRadius_le_entry F i j))).trans (min_le_powerSeriesRadius_mul _ _)
  · have hg : q * PowerSeries.derivative K g = c a₀ * g := padicMonomialSolution_equation a ht
    have hF : q • formalMatrixDerivative F = c.mapMatrix N * F :=
      translatedNilpotentSolution_equation ht hN
    have hc : c.mapMatrix (a₀ • (1 : Matrix ι ι K)) = c a₀ • 1 := by
      calc
        _ = c a₀ • c.mapMatrix (1 : Matrix ι ι K) :=
          Matrix.map_smul' c a₀ _ c.map_mul
        _ = _ := by rw [map_one]
    change q • formalMatrixDerivative (g • F) = c.mapMatrix (N + a₀ • 1) * (g • F)
    calc
      _ = (q * PowerSeries.derivative K g) • F + g • (q • formalMatrixDerivative F) := by
        rw [formalMatrixDerivative_smul, smul_add, smul_smul, smul_comm q g]
      _ = (c a₀ * g) • F + g • (c.mapMatrix N * F) := by rw [hg, hF]
      _ = _ := by rw [map_add, hc, Matrix.mul_smul, add_mul, smul_mul_assoc,
        one_mul, smul_add, smul_smul, mul_comm g, add_comm]

/-- The translated residue equation has a normalized solution up to the norm
of the center for any split residue with p-integral eigenvalues. -/
theorem exists_padicRegularSingularSolution_of_splits
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] {t : K} (ht : t ≠ 0)
    (M : Matrix ι ι K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x) :
    ∃ W : Matrix ι ι K⟦X⟧,
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      (‖t‖₊ : ℝ≥0∞) ≤ matrixPowerSeriesRadius W ∧
      (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative W =
        (PowerSeries.C K).mapMatrix M * W := by
  classical
  let s := M.charpoly.roots.toFinset
  obtain ⟨P, hPSum, hP⟩ := exists_matrixSpectralProjectors_of_splits M hSplit
  let B (i : s) := M - (i : K) • 1
  let N (i : s) := B i * P i
  let q := PowerSeries.C K t + PowerSeries.X
  let c : Matrix ι ι K →+* Matrix ι ι K⟦X⟧ := (PowerSeries.C K).mapMatrix
  let D := StrictEUnit.matrixDerivative (PowerSeries.derivative K) (n := ι)
  have hRoot (i : s) : (i : K) ∈ M.charpoly.roots := Multiset.mem_toFinset.mp i.property
  have hBlock (i : s) : ∃ W : Matrix ι ι K⟦X⟧,
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      (‖t‖₊ : ℝ≥0∞) ≤ matrixPowerSeriesRadius W ∧
      q • D W = c (N i + (i : K) • 1) * W := by
    have hPos : 0 < M.charpoly.roots.count (i : K) :=
      Multiset.count_pos.mpr (hRoot i)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
    have hPow (n : ℕ) : P i ^ (n + 1) = P i := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, (hP i).1]
    have hNil : N i ^ (d + 1) = 0 := by
      have h := (hP i).2.2
      rw [hd] at h
      change (B i) ^ (d + 1) * P i = 0 at h
      change (B i * P i) ^ (d + 1) = 0
      rw [(hP i).2.1.mul_pow, hPow, h]
    obtain ⟨a, ha⟩ := hRoots (i : K) (hRoot i)
    simpa only [ha] using exists_padicRegularSingularSolution_of_scalar_add_nilpotent p a ht hNil
  choose W hW₀ hWRadius hW using hBlock
  let V (i : s) := c (P i) * W i
  refine ⟨∑ i, V i, ?_, ?_, ?_⟩
  · rw [map_sum, ← hPSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show V i = c (P i) * W i from rfl, map_mul, hW₀, mul_one]
    apply Matrix.ext
    intro j k
    exact PowerSeries.constantCoeff_C (P i j k)
  · refine le_iInf fun j => le_iInf fun k => ?_
    rw [Matrix.sum_apply]
    apply le_powerSeriesRadius_sum
    intro i _
    have hc : (‖t‖₊ : ℝ≥0∞) ≤ matrixPowerSeriesRadius (c (P i)) := by
      refine le_iInf fun j => le_iInf fun k => ?_
      change (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (PowerSeries.C K (P i j k))
      rw [powerSeriesRadius_C]
      exact le_top
    exact ((le_min hc (hWRadius i)).trans (min_le_matrixPowerSeriesRadius_mul _ _)).trans
      (matrixPowerSeriesRadius_le_entry (V i) j k)
  · change q • D (∑ i, V i) = c M * ∑ i, V i
    rw [map_sum, Finset.smul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hConst : D (c (P i)) = 0 := by
      apply Matrix.ext
      intro j k
      exact PowerSeries.derivative_C (P i j k)
    have hMP : M * P i = P i * (N i + (i : K) • 1) := by
      have hComm : B i * P i = P i * B i := (hP i).2.1.eq
      have hAbsorb : P i * N i = B i * P i := by
        change P i * (B i * P i) = _
        rw [← mul_assoc, ← hComm, mul_assoc, (hP i).1]
      calc
        _ = (B i + (i : K) • 1) * P i := by rw [show B i + (i : K) • 1 = M from sub_add_cancel _ _]
        _ = _ := by rw [add_mul, mul_add, smul_mul_assoc, Matrix.mul_smul, one_mul, mul_one, hAbsorb]
    change q • D (c (P i) * W i) = c M * (c (P i) * W i)
    rw [StrictEUnit.matrixDerivative_mul, hConst, zero_mul, zero_add, ← Matrix.mul_smul,
      hW, ← mul_assoc, ← map_mul, ← hMP, map_mul, mul_assoc]

end EValuesFactorization
