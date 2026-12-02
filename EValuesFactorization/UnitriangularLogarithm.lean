import EValuesFactorization.PolynomialPowerODE
import EValuesFactorization.UnitriangularPowerTangent

/-! Points of a unitriangular affine group and its Lie algebra are equivalent
via polynomial powers, naturally in Hopf morphisms. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped Polynomial Matrix TensorProduct BigOperators

universe u

/-- A faithful unitriangular presentation by generating matrix entries. -/
structure UnitriangularHopfPresentation (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] (n : ℕ) where
  matrix : (Matrix (Fin n) (Fin n) H)ˣ
  comul : ∀ i j, Coalgebra.comul (R := k) (matrix.val i j) =
    ∑ l, matrix.val i l ⊗ₜ[k] matrix.val l j
  counit : ∀ i j, Coalgebra.counit (R := k) (matrix.val i j) = if i = j then 1 else 0
  upper : matrix.val.BlockTriangular id
  diagonal : ∀ i, matrix.val i i = 1
  generates : Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => matrix.val ij.1 ij.2) = ⊤

namespace UnitriangularHopfPresentation

variable {k H A : Type u} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  {n m : ℕ} (P : UnitriangularHopfPresentation k H n)

/-- The unique polynomial curve interpolating all nonnegative powers of a point. -/
def powerCurve (p : H →ₐ[k] k) : H →ₐ[k] k[X] :=
  (existsUnique_unitriangularHopfPolynomialPower P.matrix P.comul P.counit P.upper
    P.diagonal P.generates p).exists.choose

theorem powerCurve_isPower (p : H →ₐ[k] k) : IsHopfPolynomialPower p (P.powerCurve p) :=
  (existsUnique_unitriangularHopfPolynomialPower P.matrix P.comul P.counit P.upper
    P.diagonal P.generates p).exists.choose_spec

/-- The polynomial group logarithm is the Lie tangent of the power curve. -/
def logarithm (p : H →ₐ[k] k) : hopfInvariantDerivations k H :=
  polynomialPowerLogarithm (P.powerCurve_isPower p)

theorem logarithm_eq_of_polynomialPower {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) : P.logarithm p = polynomialPowerLogarithm hγ := by
  have h := hγ.unique (P.powerCurve_isPower p)
  subst γ
  rfl

theorem logarithm_injective : Injective P.logarithm := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  intro p q h
  have hp := P.powerCurve_isPower p
  have hq := P.powerCurve_isPower q
  have hCurve := hp.eq_of_logarithm_eq hq h
  have he := hp 1
  rw [hCurve] at he
  simpa only [pow_one] using he.symm.trans (hq 1)

theorem logarithm_surjective : Surjective P.logarithm := by
  intro D
  obtain ⟨p, q, hq, hc⟩ := exists_unitriangularPolynomialPower_with_counitTangent P.matrix
    P.comul P.counit P.upper P.diagonal P.generates D
  refine ⟨p, ?_⟩
  apply hopfLieMatrixHom_injective P.matrix.val P.comul P.generates
  ext i j
  change Bialgebra.counitAlgHom k H ((P.logarithm p).val (P.matrix.val i j)) =
    Bialgebra.counitAlgHom k H (D.val (P.matrix.val i j))
  rw [P.logarithm_eq_of_polynomialPower hq, polynomialPowerLogarithm_counit, hc]

/-- Polynomial logarithm is a bijection from group points to the underlying Lie space. -/
def logarithmEquiv : (H →ₐ[k] k) ≃ hopfInvariantDerivations k H :=
  Equiv.ofBijective P.logarithm ⟨P.logarithm_injective, P.logarithm_surjective⟩

/-- Logarithm turns precomposition of group points into the linear differential. -/
theorem logarithm_natural (Q : UnitriangularHopfPresentation k A m) (f : A →ₐc[k] H)
    (p : H →ₐ[k] k) :
    Q.logarithm (p.comp (f : A →ₐ[k] H)) = hopfInvariantDerivationsMap f (P.logarithm p) := by
  rw [Q.logarithm_eq_of_polynomialPower ((P.powerCurve_isPower p).precompose f)]
  exact (polynomialPowerLogarithm_natural (P.powerCurve_isPower p) f).symm

omit [CharZero k] in
theorem tangentMatrix_strictUpper (D : hopfInvariantDerivations k H)
    (i j : Fin n) (h : ¬ i < j) : hopfLieMatrix P.matrix.val D i j = 0 := by
  change Bialgebra.counitAlgHom k H (D.val (P.matrix.val i j)) = 0
  rcases (le_of_not_gt h).lt_or_eq with h' | h'
  · rw [P.upper h', map_zero, map_zero]
  · subst j
    rw [P.diagonal, D.val.map_one_eq_zero, map_zero]

omit [CharZero k] in
theorem tangentMatrix_nilpotent (D : hopfInvariantDerivations k H) :
    IsNilpotent (hopfLieMatrix P.matrix.val D) :=
  isNilpotent_of_strictBlockTriangular id _ (P.tangentMatrix_strictUpper D)

/-- At every rational point the generating matrix is the finite matrix
exponential of the actual logarithm Lie matrix. -/
theorem pointMatrix_eq_exp_logarithm (p : H →ₐ[k] k) :
    P.matrix.val.map p = IsNilpotent.exp (hopfLieMatrix P.matrix.val (P.logarithm p)) := by
  let D := P.logarithm p
  let N := hopfLieMatrix P.matrix.val D
  let γ := P.powerCurve p
  have hγ := P.powerCurve_isPower p
  have hN : IsNilpotent N := P.tangentMatrix_nilpotent D
  have hD : matrixDerivative D.val P.matrix.val = P.matrix.val * (algebraMap k H).mapMatrix N := by
    ext i j
    exact hopfInvariantDerivation_matrixCoefficient P.matrix.val P.comul D i j
  have hOne : P.matrix.val.map (Bialgebra.counitAlgHom k H) = 1 := by
    ext i j
    exact (P.counit i j).trans Matrix.one_apply.symm
  obtain ⟨q, hq, hq₀⟩ :=
    exists_hopfPolynomialPoint_matrixExponential P.matrix.val P.generates hOne D.val N hN hD
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  have hγ₀ : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k H := by
    simpa only [Nat.cast_zero, pow_zero] using hγ 0
  have hEq : q = γ := polynomialAlgHom_eq_of_derivative_eq D.val q γ (hq₀.trans hγ₀.symm)
    (polynomialExponential_intertwines_derivation P.matrix.val P.generates D.val N hN hD q hq)
    (polynomialPower_derivative hγ)
  have hp : (Polynomial.aeval (1 : k)).comp γ = p := by
    simpa only [Nat.cast_one, pow_one] using hγ 1
  calc
    P.matrix.val.map p = (P.matrix.val.map γ).map (Polynomial.aeval (1 : k)) := by rw [← hp]; rfl
    _ = IsNilpotent.exp N := by
      rw [← hEq, hq, polynomialMatrixExponential_eval N hN, one_smul]

end UnitriangularHopfPresentation

end

end EValuesFactorization
