import EValuesFactorization.MatrixGaussTranslation
import EValuesFactorization.TateDiskDerivative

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

end TateDisk
end EValuesFactorization
