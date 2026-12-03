import EValuesFactorization.SelectedBorelInfinityPhaseData
import SelectedFuchsSourceData

/-! Phase data for the exact Borel tuple retained by the strict origin construction. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix NumberField

namespace EValuesFactorization

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The strict selected source supplies all the same local phase inputs, with
its own clearing and its original coefficient-field embedding. -/
theorem selectedFuchsSourceData_reciprocalPhaseData {K : Type*} [Field K] [NumberField K]
    [Algebra K WideE.AlgebraicComplex] [Algebra.IsAlgebraic K WideE.AlgebraicComplex]
    (G : PowerSeries K) (a : ℕ → WideE.AlgebraicComplex)
    (n : ℕ) (hr : 0 < n + 1) (c : Fin (n + 1) → RatFunc K)
    (T : (𝓞 K)[X]) (UI : Matrix (Fin (n + 1)) (Fin (n + 1)) (𝓞 K)[X]) (E : ℝ)
    (hSource : SelectedFuchsSourceData G a (algebraMap K WideE.AlgebraicComplex) (n + 1) hr c T UI E)
    (b : WideE.AlgebraicComplex) :
    let t := T.map (algebraMap (𝓞 K) K)
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X] :=
      Matrix.of (fun i j => (UI i j).map (algebraMap (𝓞 K) K))
    BorelReciprocalPhaseFaceData (n + 1)
      (fun i => (sameCompanionScalarTuple (n + 1) hr t U i).map (algebraMap K WideE.AlgebraicComplex)) b := by
  let t := T.map (algebraMap (𝓞 K) K)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X] :=
    Matrix.of (fun i j => (UI i j).map (algebraMap (𝓞 K) K))
  rcases hSource with ⟨_, hT, hClear, _, _, _, _, hE, hDen, _⟩
  have hInt (l : ℕ) : IsIntegral ℤ (t.coeff l) := by
    change IsIntegral ℤ ((T.map (algebraMap (𝓞 K) K)).coeff l)
    rw [coeff_map]
    exact NumberField.RingOfIntegers.isIntegral_coe _
  have hSub : HasSubfactorialConnectionDenominators t U := by
    intro ε hε
    obtain ⟨C, hC, hPow⟩ := WideE.exists_exp_pow_le_factorial_rpow E ε hE hε
    refine ⟨E * C, one_le_mul_of_one_le_of_one_le hE hC, fun s => ?_⟩
    obtain ⟨d, hd, hBound, hPrefix⟩ := hDen s
    refine ⟨d, hd, hBound.trans ?_, hPrefix⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPow s) (zero_le_one.trans hE)
  exact borelCompanion_algebraicReciprocalPhase b n c t U hT hClear hInt hSub

end EValuesFactorization
