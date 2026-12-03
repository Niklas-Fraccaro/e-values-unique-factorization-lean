import EValuesFactorization.LaurentFourierGauge
import EValuesFactorization.RationalFourierRank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Matrix equations at zero and infinity supply the hypotheses in the Fourier rank formula. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "S" => F⸨X⸩
local notation "C" => (HahnSeries.C : F →+* S)
local notation "ξ" => (RatFunc.X : F)

/-- The transformed parameter plus a constant matrix is invertible over the
rational function field, since its determinant is a monic characteristic polynomial. -/
theorem rationalParameter_add_matrix_mulVec_injective (M : Matrix ι ι K) :
    Function.Injective
      ((M.map (algebraMap K F) + Matrix.scalar ι ξ).mulVec : (ι → F) → (ι → F)) := by
  let e := algebraMap K[X] F
  have hC (a : K) : e (Polynomial.C a) = algebraMap K F a :=
    (IsScalarTower.algebraMap_apply K K[X] F a).symm
  have hX : e Polynomial.X = ξ := RatFunc.algebraMap_X
  have hMap : e.mapMatrix (Matrix.charmatrix (-M)) = M.map (algebraMap K F) + Matrix.scalar ι ξ := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [Matrix.charmatrix_apply_eq, Matrix.scalar_apply, hC, hX, add_comm]
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.scalar_apply, hC, hij]
  rw [← hMap, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  apply isUnit_iff_ne_zero.mpr
  simpa only [e, map_zero] using (RatFunc.algebraMap_injective K).ne (Matrix.charpoly_monic (-M)).ne_zero

/-- For a Laurent connection with a nonresonant origin gauge and an infinity
gauge with constant leading matrix, the generic Fourier connection has rank
equal to the original rank. The scalar Fourier parameter ensures the leading
map at infinity is injective even when the constant matrix is singular. -/
theorem rationalFourier_finrank_of_localGaugeEquations
    (A : Matrix ι ι (LaurentPolynomial K)) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (M₀ : Matrix ι ι F) (Minf : Matrix ι ι K) (Rinf : Matrix ι ι S)
    (hM₀ : ∀ n : ℤ, Function.Injective fun v : ι → F => (fun i => (n : F) * v i) + M₀ *ᵥ v)
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * (rationalFourierMatrix A).map (laurentPolynomialToSeries (k := F)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : F) • C.mapMatrix M₀) * H₀.val)
    (hGinf : Hinf.val * (rationalFourierMatrix A).map (laurentPolynomialToSeriesAtInfinity (K := F)) =
      Hinf.val.map laurentInfinityDerivation + (C.mapMatrix (Minf.map (algebraMap K F)) + Rinf) * Hinf.val) :
    FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι := by
  let T := Minf.map (algebraMap K F) + Matrix.scalar ι ξ
  refine rationalFourier_finiteDimensional_and_finrank A H₀ Hinf M₀ T Rinf hM₀
    (rationalParameter_add_matrix_mulVec_injective Minf) hRinf ?_ ?_
  · intro v
    dsimp only
    intro i
    let f := laurentGaugeAction H₀.val laurentPolynomialToSeries v
    have h := laurentGaugeAction_fourierRelation laurentPolynomialToSeries laurentOrdinaryDerivation
      laurentPolynomialToSeries_finiteLaurentDerivation (rationalFourierMatrix A) H₀.val
      (single (-1 : ℤ) (1 : F) • C.mapMatrix M₀) ξ hG₀ v
    change laurentGaugeAction H₀.val laurentPolynomialToSeries (rationalFourierRelation A v) =
      (fun i => laurentOrdinaryDerivation (f i)) +
        (single (-1 : ℤ) (1 : F) • C.mapMatrix M₀) *ᵥ f + ξ • f at h
    have hScale : (single (-1 : ℤ) (1 : F) • C.mapMatrix M₀) *ᵥ f =
        single (-1 : ℤ) (1 : F) • (C.mapMatrix M₀ *ᵥ f) := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    rw [hScale] at h
    change laurentGaugeAction H₀.val laurentPolynomialToSeries (rationalFourierRelation A v) i = _
    rw [congrFun h i]
    change single (-1 : ℤ) (1 : F) * laurentEuler (f i) +
      single (-1 : ℤ) (1 : F) * (C.mapMatrix M₀ *ᵥ f) i + ξ • f i = _
    rw [← mul_add]
  · intro v
    dsimp only
    intro i
    let f := laurentGaugeAction Hinf.val laurentPolynomialToSeriesAtInfinity v
    have h := laurentGaugeAction_fourierRelation laurentPolynomialToSeriesAtInfinity laurentInfinityDerivation
      laurentPolynomialToSeriesAtInfinity_finiteLaurentDerivation (rationalFourierMatrix A) Hinf.val
      (C.mapMatrix (Minf.map (algebraMap K F)) + Rinf) ξ hGinf v
    change laurentGaugeAction Hinf.val laurentPolynomialToSeriesAtInfinity (rationalFourierRelation A v) =
      (fun i => laurentInfinityDerivation (f i)) +
        (C.mapMatrix (Minf.map (algebraMap K F)) + Rinf) *ᵥ f + ξ • f at h
    have hT : C.mapMatrix T *ᵥ f = C.mapMatrix (Minf.map (algebraMap K F)) *ᵥ f + ξ • f := by
      have hShift : C.mapMatrix (Matrix.scalar ι ξ) = Matrix.scalar ι (C ξ) := by
        simp only [Matrix.scalar_apply]
        exact Matrix.diagonal_map (map_zero C)
      change C.mapMatrix (Minf.map (algebraMap K F) + Matrix.scalar ι ξ) *ᵥ f = _
      rw [map_add, Matrix.add_mulVec, hShift, Matrix.scalar_apply, Matrix.diagonal_const_mulVec]
      congr 1
      funext a
      simpa only [Pi.smul_apply, smul_eq_mul] using
        (HahnSeries.C_mul_eq_smul (r := ξ) (x := f a))
    change laurentGaugeAction Hinf.val laurentPolynomialToSeriesAtInfinity (rationalFourierRelation A v) i =
      -(single (1 : ℤ) (1 : F) * laurentEuler (f i)) + (C.mapMatrix T *ᵥ f) i + (Rinf *ᵥ f) i
    rw [congrFun h i, hT, Matrix.add_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, laurentInfinityDerivation_apply]
    abel

end EValuesFactorization
