import WideE.GaloisKernelReduction
import WideE.HopfLieMap
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial power curves determine functorial logarithms at the identity.
Unitriangular groups provide such curves by finite binomial expansion. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Polynomial

variable {k H Q : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [CommRing Q] [HopfAlgebra k Q]

/-- A polynomial curve that interpolates the nonnegative powers of a group point. -/
def IsHopfPolynomialPower (p : H →ₐ[k] k) (γ : H →ₐ[k] k[X]) : Prop :=
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  ∀ n : ℕ, (Polynomial.aeval (n : k)).comp γ = p ^ n

private theorem polynomial_ext_nat_eval {p q : k[X]}
    (h : ∀ n : ℕ, p.eval (n : k) = q.eval (n : k)) : p = q := by
  by_contra hn
  apply Set.infinite_range_of_injective (Nat.cast_injective (R := k))
  apply (Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr hn)).subset
  rintro _ ⟨n, rfl⟩
  change (p - q).eval (n : k) = 0
  rw [Polynomial.eval_sub, h, sub_self]

theorem IsHopfPolynomialPower.unique {p : H →ₐ[k] k} {γ η : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (hη : IsHopfPolynomialPower p η) : γ = η := by
  apply AlgHom.ext
  intro a
  apply polynomial_ext_nat_eval
  intro n
  exact DFunLike.congr_fun ((hγ n).trans (hη n).symm) a

omit [CharZero k] in
theorem IsHopfPolynomialPower.precompose {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (f : Q →ₐc[k] H) :
    IsHopfPolynomialPower (p.comp (f : Q →ₐ[k] H)) (γ.comp (f : Q →ₐ[k] H)) := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  letI : Group (Q →ₐ[k] k) := hopfPointGroup
  intro n
  change ((Polynomial.aeval (n : k)).comp γ).comp (f : Q →ₐ[k] H) =
    (p.comp (f : Q →ₐ[k] H)) ^ n
  rw [hγ n]
  exact (hopfPointPrecompose (A := k) f).map_pow p n

private theorem polynomial_coeff_one_mul (a b : k[X]) :
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + b.coeff 0 * a.coeff 1 := by
  have h (c : k[X]) : c.derivative.eval 0 = c.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [← h, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    h, h, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  ring

private def polynomialPowerCounitDerivation (γ : H →ₐ[k] k[X])
    (h₀ : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k H) :
    hopfCounitDerivations k H k := by
  have he (a : H) : (γ a).coeff 0 = Bialgebra.counitAlgHom k H a := by
    rw [Polynomial.coeff_zero_eq_aeval_zero]
    exact DFunLike.congr_fun h₀ a
  refine ⟨(Polynomial.lcoeff k 1).comp γ.toLinearMap, fun a b => ?_⟩
  change (γ (a * b)).coeff 1 = Bialgebra.counitAlgHom k H a * (γ b).coeff 1 +
    Bialgebra.counitAlgHom k H b * (γ a).coeff 1
  rw [map_mul, polynomial_coeff_one_mul, he, he]

/-- The logarithm of a polynomial power curve is its Lie tangent at zero. -/
def polynomialPowerLogarithm {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) : hopfInvariantDerivations k H :=
  hopfLieVectorInvariantDerivations ((hopfLieDerivationEquiv k H k).symm
    (polynomialPowerCounitDerivation γ (by
      have h := hγ 0
      simpa only [Nat.cast_zero, pow_zero] using h)))

theorem polynomialPowerLogarithm_counit {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (a : H) :
    Bialgebra.counitAlgHom k H ((polynomialPowerLogarithm hγ).val a) = (γ a).coeff 1 := by
  rw [polynomialPowerLogarithm, hopfLieVectorInvariantDerivations_counit,
    hopfLieDerivationEquiv_symm_apply]
  rfl

omit [CharZero k] in
private theorem invariantDerivation_eq_of_counit (u v : hopfInvariantDerivations k Q)
    (h : ∀ a : Q, Bialgebra.counitAlgHom k Q (u.val a) = Bialgebra.counitAlgHom k Q (v.val a)) :
    u = v := by
  let e : HopfLieVector k Q k ≃ₗ[k] hopfInvariantDerivations k Q := hopfLieVectorInvariantDerivations
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  apply congrArg e
  apply LinearMap.ext
  intro z
  obtain ⟨a, rfl⟩ := hopfCotangentProjection_surjective k Q z
  exact (hopfLieVectorInvariantDerivations_counit x a).symm.trans
    ((h a).trans (hopfLieVectorInvariantDerivations_counit y a))

/-- The logarithm commutes with the differential of a group map. -/
theorem polynomialPowerLogarithm_natural {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (f : Q →ₐc[k] H) :
    hopfInvariantDerivationsMap f (polynomialPowerLogarithm hγ) =
      polynomialPowerLogarithm (hγ.precompose f) := by
  apply invariantDerivation_eq_of_counit
  intro a
  rw [hopfInvariantDerivationsMap_counit, polynomialPowerLogarithm_counit,
    polynomialPowerLogarithm_counit]
  rfl

end

end EValuesFactorization
