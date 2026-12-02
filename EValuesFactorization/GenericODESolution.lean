import EValuesFactorization.MatrixGaussTranslation
import EValuesFactorization.TateDiskDerivative
import FundamentalMatrixConstants

/-! Generic solutions on disks strictly inside an ordinary analytic matrix radius. -/

noncomputable section

open Polynomial
open scoped PowerSeries NNReal ENNReal

namespace EValuesFactorization

/-- Entrywise formal differentiation of a power-series matrix. -/
def formalMatrixDerivative {K ι : Type*} [CommRing K] (Y : Matrix ι ι K⟦X⟧) :
    Matrix ι ι K⟦X⟧ :=
  Y.map (PowerSeries.derivative K)

private theorem mapMatrix_smul_ringHom {R S ι : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [DecidableEq ι] (f : R →+* S) (a : R) (M : Matrix ι ι R) :
    f.mapMatrix (a • M) = f a • f.mapMatrix M :=
  Matrix.map_smul' f a M f.map_mul

namespace TateDisk

open UniformSpace.Completion

variable {K E ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {t : E}

private def polynomialIntoDisk : K[X] →+* TateDisk K r :=
  (UniformSpace.Completion.coeRingHom : GaussPolynomial K r →+* TateDisk K r)

private theorem taylor_polynomialIntoDisk (P : K[X]) :
    taylor r (polynomialIntoDisk (r := r) P) = Polynomial.coeToPowerSeries.ringHom P :=
  taylor_coe r (show GaussPolynomial K r from P)

omit [CompleteSpace K] in
private theorem shift_polynomialIntoDisk (ht : IsGaussPoint (K := K) r t) (P : K[X]) :
    taylor r (translateToGaussPoint ht (polynomialIntoDisk P)) = polynomialTaylorAt t P :=
  taylor_translateToGaussPoint_coe ht (show GaussPolynomial K r from P)

/-- Translation transports an ordinary analytic fundamental matrix to a generic horizontal
matrix with at least the Gauss radius. The equation uses a common nonzero polynomial
denominator, which is invertible in the target power series ring. -/
theorem exists_generic_solution_of_lt_ordinary_radius
    (ht : IsGaussPoint (K := K) r t) (q : K[X]) (hq : q ≠ 0)
    (P : Matrix ι ι K[X]) (Y : Matrix ι ι K⟦X⟧)
    (hDet : Y.det ≠ 0) (hRadius : (r : ℝ≥0∞) < matrixPowerSeriesRadius Y)
    (hY : Polynomial.coeToPowerSeries.ringHom q • formalMatrixDerivative Y =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix P * Y) :
    ∃ Z : Matrix ι ι E⟦X⟧,
      IsUnit Z ∧ (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius Z ∧
      IsUnit (polynomialTaylorAt t q) ∧
      polynomialTaylorAt t q • formalMatrixDerivative Z = (polynomialTaylorAt t).mapMatrix P * Z := by
  obtain ⟨A, hA, hAUnit, hAConverges⟩ := exists_matrix_translateToGaussPoint_of_lt_radius
    ht Y hDet hRadius
  let dA : Matrix ι ι (TateDisk K r) := A.map derivative
  let poly : K[X] →+* TateDisk K r := polynomialIntoDisk
  let tay : TateDisk K r →+* K⟦X⟧ := taylor r
  let shift : TateDisk K r →+* E⟦X⟧ := (taylor r).comp (translateToGaussPoint ht)
  let Z := shift.mapMatrix A
  have hDerivTay : tay.mapMatrix dA = formalMatrixDerivative Y := by
    rw [← hA]
    apply Matrix.ext
    intro i j
    exact taylor_derivative (A i j)
  have hDerivShift : shift.mapMatrix dA = formalMatrixDerivative Z := by
    apply Matrix.ext
    intro i j
    change taylor r (translateToGaussPoint ht (derivative (A i j))) =
      PowerSeries.derivative E (taylor r (translateToGaussPoint ht (A i j)))
    rw [translateToGaussPoint_derivative, taylor_derivative]
  have hTayPoly : tay.mapMatrix (poly.mapMatrix P) = Polynomial.coeToPowerSeries.ringHom.mapMatrix P :=
    Matrix.ext fun i j => taylor_polynomialIntoDisk (r := r) (P i j)
  have hTayQ : tay (poly q) = Polynomial.coeToPowerSeries.ringHom q :=
    taylor_polynomialIntoDisk (r := r) q
  have hDisk : poly q • dA = poly.mapMatrix P * A := by
    have hInjective : Function.Injective (tay.mapMatrix : Matrix ι ι (TateDisk K r) →+* _) :=
      Matrix.map_injective (taylor_injective r)
    apply hInjective
    rw [mapMatrix_smul_ringHom, map_mul, hDerivTay, hTayPoly, hTayQ, hA]
    exact hY
  have hQ : IsUnit (polynomialTaylorAt t q) := by
    have hNonzero : algebraMap K[X] (RatFunc K) q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hq)
    have hUnit : IsUnit (algebraMap K[X] (RatFunc K) q) := isUnit_iff_ne_zero.mpr hNonzero
    have hMapped := hUnit.map (rationalTaylorAt (Fact.out : 0 < r) ht)
    simpa only [rationalTaylorAt_algebraMap] using hMapped
  refine ⟨Z, hAUnit, hAConverges, hQ, ?_⟩
  have hShiftPoly : shift.mapMatrix (poly.mapMatrix P) = (polynomialTaylorAt t).mapMatrix P :=
    Matrix.ext fun i j => shift_polynomialIntoDisk ht (P i j)
  have hShiftQ : shift (poly q) = polynomialTaylorAt t q :=
    shift_polynomialIntoDisk ht q
  have hTransport := congrArg shift.mapMatrix hDisk
  rw [mapMatrix_smul_ringHom, map_mul, hDerivShift, hShiftPoly, hShiftQ] at hTransport
  exact hTransport

/-- Multiply the translated regular-singular reduction by a local exponential
of its residue to obtain a horizontal matrix for the original clearing. -/
theorem exists_generic_solution_of_regularSingular_reduction
    (ht : IsGaussPoint (K := K) r t) (ht₀ : t ≠ 0)
    (T : K[X]) (U : Matrix ι ι K[X]) (M : Matrix ι ι K)
    (Y : Matrix ι ι K⟦X⟧) (hDet : Y.det ≠ 0)
    (hRadius : (r : ℝ≥0∞) < matrixPowerSeriesRadius Y)
    (hY : (Polynomial.coeToPowerSeries.ringHom (X * T)) • formalMatrixDerivative Y =
      (PowerSeries.X : K⟦X⟧) • (Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) -
        Polynomial.coeToPowerSeries.ringHom T • (Y * (PowerSeries.C K).mapMatrix M))
    (W : Matrix ι ι E⟦X⟧) (hWUnit : IsUnit W) (hWRadius : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius W)
    (hW : (PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative W =
      (PowerSeries.C E).mapMatrix (M.map (algebraMap K E)) * W) :
    ∃ Z : Matrix ι ι E⟦X⟧, IsUnit Z ∧ (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius Z ∧
      polynomialTaylorAt t T • formalMatrixDerivative Z = (polynomialTaylorAt t).mapMatrix U * Z := by
  obtain ⟨A, hA, hAUnit, hAConverges⟩ :=
    exists_matrix_translateToGaussPoint_of_lt_radius ht Y hDet hRadius
  let poly : K[X] →+* TateDisk K r := polynomialIntoDisk
  let tay : TateDisk K r →+* K⟦X⟧ := taylor r
  let shift : TateDisk K r →+* E⟦X⟧ := (taylor r).comp (translateToGaussPoint ht)
  let F := shift.mapMatrix A
  let τ : K[X] →+* E⟦X⟧ := polynomialTaylorAt t
  let Q : E⟦X⟧ := PowerSeries.C E t + PowerSeries.X
  let N := (PowerSeries.C E).mapMatrix (M.map (algebraMap K E))
  let dA : Matrix ι ι (TateDisk K r) := A.map derivative
  let C₀ : Matrix ι ι (TateDisk K r) := poly.mapMatrix (M.map Polynomial.C)
  have hD₁ : tay.mapMatrix dA = formalMatrixDerivative Y := by
    rw [← hA]
    exact Matrix.ext fun i j => taylor_derivative (A i j)
  have hD₂ : shift.mapMatrix dA = formalMatrixDerivative F := by
    apply Matrix.ext
    intro i j
    change taylor r (translateToGaussPoint ht (derivative (A i j))) =
      PowerSeries.derivative E (taylor r (translateToGaussPoint ht (A i j)))
    rw [translateToGaussPoint_derivative, taylor_derivative]
  have hP₁ (S : K[X]) : tay (poly S) = Polynomial.coeToPowerSeries.ringHom S :=
    taylor_polynomialIntoDisk (r := r) S
  have hP₂ (S : K[X]) : shift (poly S) = τ S := shift_polynomialIntoDisk ht S
  have hX : τ X = Q := by
    change (↑(Polynomial.taylor t ((X : K[X]).map (algebraMap K E))) : E⟦X⟧) =
      PowerSeries.C E t + PowerSeries.X
    rw [Polynomial.map_X, Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_C, add_comm]
  have hC₁ : tay.mapMatrix C₀ = (PowerSeries.C K).mapMatrix M := by
    apply Matrix.ext
    intro i j
    change tay (poly (Polynomial.C (M i j))) = PowerSeries.C K (M i j)
    exact (hP₁ _).trans (Polynomial.coe_C _)
  have hC₂ : shift.mapMatrix C₀ = N := by
    apply Matrix.ext
    intro i j
    change shift (poly (Polynomial.C (M i j))) = PowerSeries.C E (algebraMap K E (M i j))
    rw [hP₂]
    change (↑(Polynomial.taylor t ((Polynomial.C (M i j)).map (algebraMap K E))) : E⟦X⟧) = _
    rw [Polynomial.map_C, Polynomial.taylor_C, Polynomial.coe_C]
  have hDisk : poly (X * T) • dA =
      poly X • (poly.mapMatrix U * A) - poly T • (A * C₀) := by
    have hInjective : Function.Injective (tay.mapMatrix : Matrix ι ι (TateDisk K r) →+* _) :=
      Matrix.map_injective (taylor_injective r)
    apply hInjective
    have hU₁ : tay.mapMatrix (poly.mapMatrix U) = Polynomial.coeToPowerSeries.ringHom.mapMatrix U :=
      Matrix.ext fun i j => hP₁ (U i j)
    simp only [map_sub, mapMatrix_smul_ringHom, map_mul, hD₁, hP₁, hU₁, hA, hC₁]
    have hTaylorX : Polynomial.coeToPowerSeries.ringHom (X : K[X]) = PowerSeries.X := Polynomial.coe_X
    rw [hA, hTaylorX]
    simpa only [map_mul, hTaylorX] using hY
  have hU₂ : shift.mapMatrix (poly.mapMatrix U) = τ.mapMatrix U :=
    Matrix.ext fun i j => hP₂ (U i j)
  have hTrans := congrArg shift.mapMatrix hDisk
  simp only [map_sub, mapMatrix_smul_ringHom, map_mul, hD₂, hP₂, hX, hU₂, hC₂] at hTrans
  change (Q * τ T) • formalMatrixDerivative F = Q • (τ.mapMatrix U * F) - τ T • (F * N) at hTrans
  rw [mul_comm Q, ← smul_smul] at hTrans
  have hProd : formalMatrixDerivative (F * W) =
      formalMatrixDerivative F * W + F * formalMatrixDerivative W :=
    StrictEUnit.matrixDerivative_mul (PowerSeries.derivative E) F W
  have hScaled : τ T • (Q • formalMatrixDerivative (F * W)) =
      Q • (τ.mapMatrix U * (F * W)) := by
    calc
      _ = (τ T • (Q • formalMatrixDerivative F)) * W +
          τ T • (F * (Q • formalMatrixDerivative W)) := by
        rw [hProd, smul_add, smul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = _ := by
        change Q • formalMatrixDerivative W = N * W at hW
        rw [hTrans, hW, sub_mul, Matrix.smul_mul, Matrix.smul_mul, mul_assoc (τ.mapMatrix U),
          mul_assoc F N, sub_add_cancel]
  have hQ : IsUnit Q := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simpa [Q, PowerSeries.constantCoeff_X] using (isUnit_iff_ne_zero.mpr ht₀)
  obtain ⟨u, hu⟩ := hQ
  refine ⟨F * W, hAUnit.mul hWUnit, (le_min hAConverges hWRadius).trans
    (min_le_matrixPowerSeriesRadius_mul _ _), ?_⟩
  rw [smul_comm (τ T) Q] at hScaled
  have hCancel := congrArg (fun Z : Matrix ι ι E⟦X⟧ => (↑u⁻¹ : E⟦X⟧) • Z) hScaled
  simpa only [smul_smul, ← hu, ← mul_assoc, Units.inv_mul, one_mul, one_smul] using hCancel

end TateDisk
end EValuesFactorization
