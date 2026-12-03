import EValuesFactorization.ConjugationCoordinateMatrix
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A polynomial matrix normalizer differentiates to an infinitesimal normalizer. -/

noncomputable section

open scoped BigOperators Matrix Polynomial

namespace EValuesFactorization

variable {k ι L : Type*} [Field k] [Infinite k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup L] [Module k L]

/-- Read one polynomial coefficient in every position of the matrix. -/
def polynomialMatrixCoefficient (n : ℕ) (X : Matrix ι ι k[X]) : Matrix ι ι k :=
  fun i j => (X i j).coeff n

omit [Infinite k] [DecidableEq ι] in
private theorem polynomialMatrixCoefficient_zero_mul (X Y : Matrix ι ι k[X]) :
    polynomialMatrixCoefficient 0 (X * Y) =
      polynomialMatrixCoefficient 0 X * polynomialMatrixCoefficient 0 Y := by
  apply Matrix.ext
  intro i j
  simp only [polynomialMatrixCoefficient, Matrix.mul_apply, Polynomial.finset_sum_coeff, Polynomial.mul_coeff_zero]

omit [Infinite k] [DecidableEq ι] in
private theorem polynomialMatrixCoefficient_one_mul (X Y : Matrix ι ι k[X]) :
    polynomialMatrixCoefficient 1 (X * Y) =
      polynomialMatrixCoefficient 1 X * polynomialMatrixCoefficient 0 Y +
      polynomialMatrixCoefficient 0 X * polynomialMatrixCoefficient 1 Y := by
  apply Matrix.ext
  intro i j
  simp only [polynomialMatrixCoefficient, Matrix.mul_apply, Matrix.add_apply, Polynomial.finset_sum_coeff,
    Polynomial.mul_coeff_one, Finset.sum_add_distrib, add_comm]

omit [Infinite k] in
private theorem matrixCoordinateScalarExtension_coeff (c : Matrix ι ι k →ₗ[k] k)
    (X : Matrix ι ι k[X]) (n : ℕ) :
    (matrixCoordinateScalarExtension c X).coeff n = c (polynomialMatrixCoefficient n X) := by
  rw [← matrixCoordinateScalarExtension_base c (polynomialMatrixCoefficient n X)]
  simp only [matrixCoordinateScalarExtension, polynomialMatrixCoefficient, Polynomial.finset_sum_coeff,
    Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Algebra.id.map_eq_id, RingHom.id_apply]

private theorem polynomialMatrixCoefficient_mem_range (e : L →ₗ[k] Matrix ι ι k)
    (he : Function.Injective e) (X : Matrix ι ι k[X])
    (hX : ∀ t : k, X.map (Polynomial.aeval t) ∈ Set.range e) (n : ℕ) :
    polynomialMatrixCoefficient n X ∈ Set.range e := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective e (LinearMap.ker_eq_bot.mpr he)
  let P := e.comp r
  have hFix (Y : Matrix ι ι k) (hY : Y ∈ Set.range e) : P Y = Y := by
    obtain ⟨u, rfl⟩ := hY
    exact congrArg e (DFunLike.congr_fun hr u)
  refine ⟨r (polynomialMatrixCoefficient n X), Matrix.ext fun i j => ?_⟩
  let c := (Matrix.entryLinearMap k k i j).comp P
  have h : matrixCoordinateScalarExtension c X = X i j := by
    apply Polynomial.funext
    intro t
    let a : k[X] →ₐ[k] k := Polynomial.aeval t
    change a (matrixCoordinateScalarExtension c X) = a (X i j)
    rw [matrixCoordinateScalarExtension_map, matrixCoordinateScalarExtension_base]
    exact congrArg (fun Y : Matrix ι ι k => Y i j) (hFix (X.map a) (hX t))
  exact (matrixCoordinateScalarExtension_coeff c X n).symm.trans
    (congrArg (fun p : k[X] => p.coeff n) h)

set_option maxHeartbeats 1300000 in
/-- If the evaluated conjugation acts on the image of the original linear
embedding at every parameter, its tangent commutator acts on that same image. -/
theorem commutator_polynomialMatrixTangent_mem_range
    (e : L →ₗ[k] Matrix ι ι k) (he : Function.Injective e) (G : (Matrix ι ι k[X])ˣ)
    (hOne : G.val.map (Polynomial.aeval (0 : k)) = 1)
    (hNorm : ∀ (t : k) (x : L),
      let Q := Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom G
      Q.val * e x * Q.inv ∈ Set.range e) (x : L) :
    let N := polynomialMatrixCoefficient 1 G.val
    N * e x - e x * N ∈ Set.range e := by
  let Y := (e x).map (Polynomial.C : k →+* k[X])
  let X := G.val * Y * G.inv
  let N := polynomialMatrixCoefficient 1 G.val
  have hX (t : k) : X.map (Polynomial.aeval t) ∈ Set.range e := by
    let a : k[X] →ₐ[k] k := Polynomial.aeval t
    let f := a.toRingHom.mapMatrix (m := ι)
    change f (G.val * Y * G.inv) ∈ Set.range e
    have hY : f Y = e x := Matrix.ext fun i j => Polynomial.aeval_C _ _
    rw [map_mul f, map_mul f, hY]
    exact hNorm t x
  have hG₀ : polynomialMatrixCoefficient 0 G.val = 1 :=
    (Matrix.ext fun i j => Polynomial.coeff_zero_eq_aeval_zero (G.val i j)).trans hOne
  have hI₀ : polynomialMatrixCoefficient 0 G.inv = 1 := by
    have h := congrArg (polynomialMatrixCoefficient 0) G.val_inv
    rw [polynomialMatrixCoefficient_zero_mul, hG₀, one_mul] at h
    rw [h]
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [polynomialMatrixCoefficient, Matrix.one_apply, h]
  have hI₁ : polynomialMatrixCoefficient 1 G.inv = -N := by
    have h := congrArg (polynomialMatrixCoefficient 1) G.val_inv
    rw [polynomialMatrixCoefficient_one_mul, hG₀, hI₀, mul_one, one_mul] at h
    have hZ : polynomialMatrixCoefficient 1 (1 : Matrix ι ι k[X]) = 0 := by
      apply Matrix.ext
      intro i j
      change ((1 : Matrix ι ι k[X]) i j).coeff 1 = 0
      by_cases h : i = j
      · rw [Matrix.one_apply, if_pos h, ← Polynomial.C_1]
        exact Polynomial.coeff_C_ne_zero one_ne_zero
      · rw [Matrix.one_apply, if_neg h, Polynomial.coeff_zero]
    exact eq_neg_of_add_eq_zero_right (h.trans hZ)
  have hY₀ : polynomialMatrixCoefficient 0 Y = e x := Matrix.ext fun _ _ => Polynomial.coeff_C_zero
  have hY₁ : polynomialMatrixCoefficient 1 Y = 0 := Matrix.ext fun i j => by
    exact Polynomial.coeff_C_ne_zero one_ne_zero
  have h := polynomialMatrixCoefficient_mem_range e he X hX 1
  change polynomialMatrixCoefficient 1 (G.val * Y * G.inv) ∈ Set.range e at h
  rw [polynomialMatrixCoefficient_one_mul, polynomialMatrixCoefficient_one_mul,
    polynomialMatrixCoefficient_zero_mul, hY₀, hY₁, hG₀, hI₀, hI₁,
    mul_zero, add_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at h
  exact h

end EValuesFactorization
