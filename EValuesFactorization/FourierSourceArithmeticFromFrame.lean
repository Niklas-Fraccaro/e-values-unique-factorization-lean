import EValuesFactorization.FourierLogSourceArithmetic
import EValuesFactorization.FourierLogBlockPrefixTransfer
import EValuesFactorization.FourierLogBlockConjugateBounds
import Mathlib.NumberTheory.NumberField.Embeddings

/-! Recover factorial-normalized arithmetic from the same rational Fourier frame. -/

noncomputable section

open HahnSeries StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix Polynomial PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

local notation "PS" => PowerSeries K
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K
local notation "LogSeries" => LaurentSeries (Polynomial K)

/-- The two number-field prefix bounds for the normalized Fourier frame
transfer to the original source coefficients in their factorial normalization. -/
theorem fourierFrame_hasSourceArithmetic
    (r : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (mode : ℕ → Matrix ι ι K) (j : ι) (d : ℕ) (hMode : ∀ t, d ≤ t → mode t = 0)
    (q : ℕ) (m : ℤ)
    (a : ℚ) (ha : ∀ k : ℤ, (a : K) ≠ (k : K)) (s : LogSeries)
    (dSource : ℕ) (hDegree : ∀ k, (s.coeff k).natDegree ≤ dSource)
    (hCoeff : let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
      let u := fourierLogBlockEquiv (a : K) ha s
      ∀ (k t : ℕ), ((u.coeff (k : ℤ)).coeff t) =
        (∑ i, ordinaryLaurentExpansion (r i) * (V * (mode t).map (algebraMap K S)) i j).coeff
          ((q : ℤ) * (k : ℤ) + m))
    (T : K[X]) (hT : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X]) (M : Matrix ι ι K)
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1)
    (hZ : (T : PS) • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z)
    (e : K →ₐ[ℚ] AlgebraicComplex) :
    let input (N D : ℕ) := ∀ k ≤ N, ∀ i j, IsIntegral ℤ ((D : K) * PowerSeries.coeff K k (Z i j))
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ N, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ input N D) →
      ∀ t : ℕ, HasStrictEArithmetic (fun n => e ((n.factorial : K) * (s.coeff (n : ℤ)).coeff t))) ∧
    (HasSubfactorialPrefixDenominators input →
      ∀ t : ℕ, WideE.HasWideEArithmetic (fun n => e ((n.factorial : K) * (s.coeff (n : ℤ)).coeff t))) := by
  let u := fourierLogBlockEquiv (a : K) ha s
  obtain ⟨B, hB, hArch⟩ :=
    exists_uniform_archimedean_clearedEulerReduction_coeff_bound T U hT Z M hZ₀ hZ
  obtain ⟨C, hC, hConj⟩ :=
    exists_archimedean_fourierFrameBlock_coeff_bound r L Z mode j d hMode q m u hCoeff B hB hArch
  obtain ⟨hStrict, hWide⟩ := fourierFrameBlock_prefixArithmetic r L Z mode j d hMode q m u hCoeff
  refine ⟨fun h t => ?_, fun h t => ?_⟩
  · exact fourierLogBlock_hasStrictSourceArithmetic a ha s dSource hDegree (hStrict h)
      ⟨C, hC, fun σ n l => hConj σ.toRingHom n l⟩ e t
  · refine fourierLogBlock_hasWideSourceArithmetic a ha s dSource hDegree (hWide h) ?_ e t
    intro ε hε
    obtain ⟨G, hG, hBound⟩ := WideE.exists_exp_pow_le_factorial_rpow C ε hC hε
    refine ⟨C * G, one_le_mul_of_one_le_of_one_le hC hG, fun σ n l => ?_⟩
    refine (hConj σ.toRingHom n l).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBound n) (zero_le_one.trans hC)

end EValuesFactorization
