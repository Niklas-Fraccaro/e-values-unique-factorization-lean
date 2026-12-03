import EValuesFactorization.RationalFourierExpansion
import Stage38OrdinarySourceTransport

/-! The Fourier expansion at infinity is an ordinary Laurent expansion after reciprocal substitution. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "F" => RatFunc K

def ordinaryLaurentExpansion : F →ₐ[K] K⸨X⸩ where
  __ := (RatFunc.coeAlgHom K).toRingHom
  commutes' c := by
    change ((algebraMap K F c : F) : K⸨X⸩) = algebraMap K K⸨X⸩ c
    rw [RatFunc.algebraMap_eq_C, RatFunc.coe_C, LaurentSeries.algebraMap_apply]

private def includeFourierPolynomial : K[X] →ₐ[K] F :=
  IsScalarTower.toAlgHom K K[X] F

private def reciprocalPolynomialMap (n : ℕ) : K[X] →ₐ[K] F :=
  Polynomial.aeval (((RatFunc.X : F) ^ n)⁻¹)

theorem ordinaryLaurentExpansion_X_pow (n : ℕ) :
    ordinaryLaurentExpansion ((RatFunc.X : F) ^ n) = single (n : ℤ) (1 : K) := by
  have hX : ordinaryLaurentExpansion (RatFunc.X : F) = single (1 : ℤ) (1 : K) :=
    RatFunc.coe_X
  rw [map_pow, hX, RatFunc.single_one_eq_pow]

private theorem ordinaryLaurentExpansion_comp_reciprocalPolynomialMap (n : ℕ) (hn : n ≠ 0) :
    ordinaryLaurentExpansion.comp (reciprocalPolynomialMap n) =
      ((stage38_laurentRamification n hn).comp rationalFourierExpansion).comp
        (includeFourierPolynomial (K := K)) := by
  apply Polynomial.algHom_ext
  change ordinaryLaurentExpansion (reciprocalPolynomialMap n (Polynomial.X : K[X])) =
    stage38_laurentRamification n hn (rationalFourierExpansion (algebraMap K[X] F Polynomial.X))
  rw [show reciprocalPolynomialMap n (Polynomial.X : K[X]) = ((RatFunc.X : F) ^ n)⁻¹ from Polynomial.aeval_X _,
    map_inv₀, ordinaryLaurentExpansion_X_pow, ← RatFunc.single_inv _ one_ne_zero, inv_one,
    RatFunc.algebraMap_X, rationalFourierExpansion_X]
  rw [← mul_neg_one (n : ℤ)]
  symm
  exact HahnSeries.embDomain_single

private theorem reciprocalPolynomialMap_injective (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (reciprocalPolynomialMap (K := K) n) := by
  intro p q hpq
  apply RatFunc.algebraMap_injective K
  apply (rationalFourierExpansion (K := K)).injective
  apply stage38_laurentRamification_injective n hn
  change (((stage38_laurentRamification n hn).comp rationalFourierExpansion).comp includeFourierPolynomial) p =
    (((stage38_laurentRamification n hn).comp rationalFourierExpansion).comp includeFourierPolynomial) q
  rw [← ordinaryLaurentExpansion_comp_reciprocalPolynomialMap n hn]
  exact congrArg ordinaryLaurentExpansion hpq

private def rationalFourierReciprocalRing (n : ℕ) (hn : n ≠ 0) : F →+* F :=
  RatFunc.liftRingHom (reciprocalPolynomialMap n).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (reciprocalPolynomialMap_injective n hn))

private theorem rationalFourierReciprocalRing_polynomial (n : ℕ) (hn : n ≠ 0) (p : K[X]) :
    rationalFourierReciprocalRing n hn (algebraMap K[X] F p) = reciprocalPolynomialMap n p := by
  simpa only [rationalFourierReciprocalRing, map_one, div_one] using
    (RatFunc.liftRingHom_apply_div (reciprocalPolynomialMap (K := K) n).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (reciprocalPolynomialMap_injective n hn)) p 1)

/-- Rewrite rational Fourier coefficients in the common reciprocal coordinate, ξ = t⁻ⁿ. -/
def rationalFourierReciprocal (n : ℕ) (hn : n ≠ 0) : F →ₐ[K] F where
  __ := rationalFourierReciprocalRing n hn
  commutes' c := by
    change rationalFourierReciprocalRing n hn (algebraMap K F c) = _
    rw [IsScalarTower.algebraMap_apply K K[X] F c, rationalFourierReciprocalRing_polynomial]
    exact (reciprocalPolynomialMap n).commutes c

theorem rationalFourierReciprocal_X (n : ℕ) (hn : n ≠ 0) :
    rationalFourierReciprocal n hn (RatFunc.X : F) = ((RatFunc.X : F) ^ n)⁻¹ := by
  rw [← RatFunc.algebraMap_X]
  exact (rationalFourierReciprocalRing_polynomial n hn Polynomial.X).trans (Polynomial.aeval_X _)

theorem ordinaryLaurentExpansion_rationalFourierReciprocal (n : ℕ) (hn : n ≠ 0) (q : F) :
    ordinaryLaurentExpansion (rationalFourierReciprocal n hn q) =
      stage38_laurentRamification n hn (rationalFourierExpansion q) := by
  have hPoly (p : K[X]) : ordinaryLaurentExpansion (rationalFourierReciprocal n hn (algebraMap K[X] F p)) =
      stage38_laurentRamification n hn (rationalFourierExpansion (algebraMap K[X] F p)) := by
    change ordinaryLaurentExpansion (rationalFourierReciprocalRing n hn (algebraMap K[X] F p)) = _
    rw [rationalFourierReciprocalRing_polynomial]
    exact AlgHom.congr_fun (ordinaryLaurentExpansion_comp_reciprocalPolynomialMap n hn) p
  induction q using RatFunc.induction_on
  rename_i p r hr
  simp only [map_div₀, hPoly]

end EValuesFactorization
