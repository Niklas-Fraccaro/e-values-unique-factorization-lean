import EValuesFactorization.FourierSourceArithmeticOfLaurentPrefactor
import EValuesFactorization.FourierSourceLaurentRowArithmetic
import EValuesFactorization.NumberFieldActualFourierMatrixRadius
import EValuesFactorization.NumberFieldCoverPrefactorRealization

/-! Arithmetic transfer from an actual lower prefactor to a tame lift. -/

noncomputable section

open HahnSeries NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial ENNReal Asymptotics Classical

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "I" d:max => Fin (d + 1)

local instance tameCoverArithmeticCharZero (K : Type*) [Field K] [CharZero K] : CharZero (LaurentSeries K) :=
  charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective

/-- The original Fourier connection and its Laurent prefactor with the
finite logarithmic exponential and the rational source exponent in each column. -/
structure RankedFourierLaurentLogFrame (K : Type*) [Field K] [CharZero K] (b : Type*) (d : ℕ) where
  connection : Matrix (I d) (I d) (LaurentPolynomial K)
  rank : FiniteDimensional (RatFunc K) (RationalFourierSpace connection) ∧
    Module.finrank (RatFunc K) (RationalFourierSpace connection) = Fintype.card (I d)
  classOf : I d → b
  exponent : b → ℚ
  distinctExponents : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, exponent i - exponent j ≠ (r : ℚ)
  nonintegerExponents : ∀ (k : b) (r : ℤ), exponent k ≠ (r : ℚ)
  logFrame : Matrix (I d) (I d) (K⸨X⸩)[X]
  prefactor : (Matrix (I d) (I d) K⸨X⸩)ˣ
  logGenerator : Matrix (I d) (I d) K
  nilpotentGenerator : IsNilpotent logGenerator
  logFactorization : logFrame = prefactor.val.map Polynomial.C *
    finiteLogMatrixExponential ((HahnSeries.C : K →+* K⸨X⸩).mapMatrix logGenerator)
  sourceEquation : ∀ j i, generalizedLogOrdinaryDerivative (exponent (classOf j) : K)
      (logPolynomialToCoefficientSeries (logFrame i j)) =
    ((fun l => logPolynomialToCoefficientSeries (logFrame l j)) ᵥ* connection.map logLaurentPolynomialEmbedding) i

variable {K b₀ b₁ : Type*} [Field K] [NumberField K] [Fintype b₀] [Fintype b₁] {d₀ d₁ : ℕ}

/-- A dual prefactor given by the inverse transpose has the same common
radius at the original finite place. -/
theorem finitePlace_min_laurentRadii_eq_of_inverseTranspose
    (v : FinitePlace K) {d : ℕ} (Y Z : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ)
    (hDual : Z.val = (Y⁻¹).valᵀ) :
    min (matrixLaurentRadius (finitePlaceLaurentUnit v Z).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v Z)⁻¹).val) =
    min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val) := by
  have hDualInv : (Z⁻¹).val = Y.valᵀ := by
    apply Z.isUnit.mul_left_cancel
    change Z.val * (Z⁻¹).val = Z.val * Y.valᵀ
    rw [Z.mul_inv, hDual, ← Matrix.transpose_mul, Y.mul_inv, Matrix.transpose_one]
  let e := laurentSeriesMap (finitePlacePadicEmbedding v)
  have hVal : (finitePlaceLaurentUnit v Z).val = ((finitePlaceLaurentUnit v Y)⁻¹).valᵀ := by
    rw [finitePlaceLaurentUnit_inv]
    change Z.val.map e = ((Y⁻¹).val.map e)ᵀ
    rw [hDual]
    rfl
  have hInv : ((finitePlaceLaurentUnit v Z)⁻¹).val = (finitePlaceLaurentUnit v Y).valᵀ := by
    rw [finitePlaceLaurentUnit_inv]
    change (Z⁻¹).val.map e = (Y.val.map e)ᵀ
    rw [hDualInv]
    rfl
  have hTranspose (A : Matrix (Fin d) (Fin d) (FinitePlacePadicCompletion v)⸨X⸩) :
      matrixLaurentRadius Aᵀ = matrixLaurentRadius A := by
    simp only [matrixLaurentRadius, Matrix.transpose_apply]
    exact iInf_comm
  rw [hVal, hInv, hTranspose, hTranspose, min_comm]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Good-place comparison of two literal Laurent frames transfers actual
strict and broad Laurent E-realization from the lower frame to the upper one. -/
theorem rationalFourierPrefactor_realization_of_tameRadiusComparison
    (lower : RankedFourierLaurentLogFrame K b₀ d₀) (upper : RankedFourierLaurentLogFrame K b₁ d₁)
    (e : K →ₐ[ℚ] κ) (bad : Finset (FinitePlace K))
    (hCompare : ∀ v ∉ bad,
      min (matrixLaurentRadius (finitePlaceLaurentUnit v lower.prefactor).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v lower.prefactor)⁻¹).val) ≤
      min (matrixLaurentRadius (finitePlaceLaurentUnit v upper.prefactor).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v upper.prefactor)⁻¹).val)) :
    ((∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (lower.prefactor.val i j)) →
      ∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (upper.prefactor.val i j)) ∧
    ((∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (lower.prefactor.val i j)) →
      ∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (upper.prefactor.val i j)) := by
  let M (k : ℕ) := (k.factorial : K)⁻¹ • lower.logGenerator ^ k
  have hModes (k : ℕ) : lower.logFrame.map (fun f => f.coeff k) =
      lower.prefactor.val * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix (M k) := by
    rw [lower.logFactorization]
    exact sourceLogFrame_coeff_of_finiteLogMatrixExponential
      lower.prefactor.val lower.logGenerator lower.nilpotentGenerator k
  have hZero : lower.prefactor.val = lower.logFrame.map (fun f => f.coeff 0) := by
    symm
    simpa only [M, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero, map_one, mul_one] using hModes 0
  have hOne : lower.logFrame.map (fun f => f.coeff 1) =
      lower.prefactor.val * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix lower.logGenerator := by
    simpa only [M, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] using hModes 1
  obtain ⟨_, _, _, radiusBad, R, _, _, _, hPos, hLowerRadius, _, _, _, hBudget⟩ :=
    exists_rationalFourierLaurentMatrixRadiusBudget lower.connection lower.rank lower.classOf
      lower.exponent lower.distinctExponents lower.nonintegerExponents lower.logFrame
      lower.sourceEquation lower.prefactor hZero lower.logGenerator hOne
  let exceptional := radiusBad ∪ bad
  have hUpperRadius (v : FinitePlace K) (hv : v ∉ exceptional) :
      R v ≤ matrixLaurentRadius (finitePlaceLaurentUnit v upper.prefactor).val := by
    have hv₀ : v ∉ radiusBad := fun h => hv (Finset.mem_union.mpr (Or.inl h))
    have hv₁ : v ∉ bad := fun h => hv (Finset.mem_union.mpr (Or.inr h))
    exact (hLowerRadius v hv₀).trans ((hCompare v hv₁).trans (min_le_left _ _))
  have hModeArithmetic := rationalFourierSource_shiftedModeArithmetic_of_actualPrefactor
    e.toRingHom lower.prefactor.val lower.logFrame M hModes
  have hRowArithmetic := rationalFourierSourceArithmetic_rows_of_shiftedModes e.toRingHom lower.logFrame
  obtain ⟨hStrict, hWide⟩ := hBudget e
  have hUpper := rationalFourierPrefactor_realization_of_radiusBudget
    upper.connection upper.rank upper.classOf upper.exponent upper.distinctExponents upper.nonintegerExponents
    upper.logFrame upper.prefactor upper.logGenerator upper.nilpotentGenerator upper.logFactorization
    upper.sourceEquation e exceptional R (fun v _ => (hPos v).1) hUpperRadius
  constructor
  · intro h
    exact hUpper.1 (hStrict (hRowArithmetic.1 (hModeArithmetic.1 h)))
  · intro h i j
    obtain ⟨u, hu⟩ := hUpper.2 (hWide (hRowArithmetic.2 (hModeArithmetic.2 h))) i j
    exact ⟨u.val, hu⟩

/-- The same comparison realizes the entries of the inverse upper
prefactor when its transpose is the prefactor of the dual Fourier frame. -/
theorem rationalFourierPrefactor_inverse_realization_of_tameRadiusComparison
    (lower : RankedFourierLaurentLogFrame K b₀ d₀)
    (Y : (Matrix (I d₁) (I d₁) K⸨X⸩)ˣ) (dual : RankedFourierLaurentLogFrame K b₁ d₁)
    (hDual : dual.prefactor.val = (Y⁻¹).valᵀ) (e : K →ₐ[ℚ] κ) (bad : Finset (FinitePlace K))
    (hCompare : ∀ v ∉ bad,
      min (matrixLaurentRadius (finitePlaceLaurentUnit v lower.prefactor).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v lower.prefactor)⁻¹).val) ≤
      min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) :
    ((∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (lower.prefactor.val i j)) →
      ∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) ∧
    ((∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (lower.prefactor.val i j)) →
      ∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) := by
  have h := rationalFourierPrefactor_realization_of_tameRadiusComparison lower dual e bad
    (fun v hv => (hCompare v hv).trans_eq
      (finitePlace_min_laurentRadii_eq_of_inverseTranspose v Y dual.prefactor hDual).symm)
  constructor
  · intro hLower i j
    obtain ⟨u, hu⟩ := h.1 hLower j i
    exact ⟨u, by simpa only [hDual, Matrix.transpose_apply] using hu⟩
  · intro hLower i j
    obtain ⟨u, hu⟩ := h.2 hLower j i
    exact ⟨u, by simpa only [hDual, Matrix.transpose_apply] using hu⟩

end EValuesFactorization
