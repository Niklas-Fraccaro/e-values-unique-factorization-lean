import EValuesFactorization.RationalFourierLocalGauge
import EValuesFactorization.RationalFourierLaurentBasis
import Stage30SolutionIndependence

/-! Independent horizontal Fourier functionals give a fundamental matrix in a rational basis. -/

noncomputable section

open StrictEUnit
open scoped Matrix

namespace EValuesFactorization

variable {K ι E : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Field E] [Algebra K E]
  [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]

local notation "F" => RatFunc K

/-- Choose a rational basis of the Fourier connection and evaluate its
independent horizontal functionals. Exact constants ensure that their square
solution matrix is invertible over the common differential field. -/
theorem exists_rationalFourier_fundamentalMatrix
    (A : Matrix ι ι (LaurentPolynomial K)) [FiniteDimensional F (RationalFourierSpace A)]
    (hRank : Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (d : Derivation K E E) (hConstants : ∀ a : E, d a = 0 → ∃ c : K, algebraMap K E c = a)
    (q : ι → RationalFourierSpace A →ₗ[F] E) (hIndependent : LinearIndependent K q)
    (hHorizontal : ∀ j v, d (q j v) = q j (rationalFourierDifferentiation A v)) :
    ∃ (b : Basis ι F (RationalFourierSpace A)) (Y : (Matrix ι ι E)ˣ),
      (∀ i, ∃ v : ι → LaurentPolynomial K,
        b i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      (∀ i j, Y.val i j = q j (b i)) ∧
        Y.val.map d = Matrix.of (fun i l => algebraMap F E
          (b.repr (rationalFourierDifferentiation A (b i)) l)) * Y.val := by
  obtain ⟨b, hLaurent⟩ := exists_rationalFourier_basis_of_laurent_vectors A hRank
  let Y : Matrix ι ι E := fun i j => q j (b i)
  let M : Matrix ι ι E := fun i l => algebraMap F E (b.repr (rationalFourierDifferentiation A (b i)) l)
  have hEquation (j i : ι) : d (Y i j) = ∑ l, M i l * Y l j := by
    change d (q j (b i)) = _
    rw [hHorizontal j (b i), ← b.sum_repr (rationalFourierDifferentiation A (b i))]
    simp only [map_sum, map_smul, M, Y, Algebra.smul_def]
  have hColumns : LinearIndependent K (fun j => Yᵀ j) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply (Fintype.linearIndependent_iff.mp hIndependent) c
    apply b.ext
    intro i
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, Matrix.transpose_apply, Y] using congrFun hc i
  have hDet := stage30_solution_matrix_det_ne_zero d hConstants M Y hEquation hColumns
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hDet)
  refine ⟨b, U, hLaurent, fun i j => congrFun (congrFun hU i) j, ?_⟩
  change U.val.map d = M * U.val
  rw [show U.val = Y from hU]
  ext i j : 1
  exact hEquation j i

end EValuesFactorization
