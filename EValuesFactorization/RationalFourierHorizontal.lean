import EValuesFactorization.RationalFourierLogSolutions

/-! Horizontality of the realized logarithmic Fourier solutions. -/

noncomputable section

open HahnSeries StrictEUnit LaurentPolynomial
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "L" => LaurentSeries (Polynomial K)

attribute [local instance] rationalFourierLogAlgebra

private theorem logReciprocalDerivative_scale (a : K) (s : L) :
    reciprocalLogSeriesDerivative a s =
      -(single (2 : ℤ) (1 : Polynomial K) * generalizedLogOrdinaryDerivative a s) := by
  rw [reciprocalLogSeriesDerivative, generalizedLogOrdinaryDerivative, ← mul_assoc,
    single_mul_single, one_mul, show (2 : ℤ) + -1 = 1 by decide]

private theorem laurentInfinityDerivation_scale (s : LaurentSeries K) :
    laurentInfinityDerivation s = -(single (2 : ℤ) (1 : K) * laurentOrdinaryDerivation s) := by
  rw [laurentInfinityDerivation_apply]
  change -(single (1 : ℤ) (1 : K) * laurentEuler s) =
    -(single (2 : ℤ) (1 : K) * (single (-1 : ℤ) (1 : K) * laurentEuler s))
  rw [← mul_assoc, single_mul_single, one_mul, show (2 : ℤ) + -1 = 1 by decide]

private theorem logReciprocalDerivative_add (a : K) (u v : L) :
    reciprocalLogSeriesDerivative a (u + v) =
      reciprocalLogSeriesDerivative a u + reciprocalLogSeriesDerivative a v := by
  simp only [logReciprocalDerivative_scale, generalizedLogOrdinaryDerivative_add, mul_add, neg_add]

private theorem logReciprocalDerivative_smul (a : K) (c : F) (s : L) :
    reciprocalLogSeriesDerivative a (c • s) =
      stage14_rationalOrdinaryDerivation c • s + c • reciprocalLogSeriesDerivative a s := by
  let t := rationalFourierExpansion c
  change reciprocalLogSeriesDerivative a (logLaurentCoefficientMap t * s) =
    logLaurentCoefficientMap (rationalFourierExpansion (stage14_rationalOrdinaryDerivation c)) * s +
      logLaurentCoefficientMap t * reciprocalLogSeriesDerivative a s
  have hScale : logLaurentCoefficientMap (laurentInfinityDerivation t) =
      -(single (2 : ℤ) (1 : Polynomial K) * logLaurentCoefficientMap (laurentOrdinaryDerivation t)) := by
    rw [laurentInfinityDerivation_scale, map_neg, map_mul, logLaurentCoefficientMap_single, map_one]
  rw [← rationalFourierExpansion_derivative, hScale, logReciprocalDerivative_scale a (_ * s),
    generalizedLogOrdinaryDerivative_logfree_mul, logReciprocalDerivative_scale a s]
  ring

/-- A lifted Fourier functional is horizontal because its transformation
intertwines multiplication by the original coordinate with reciprocal differentiation. -/
theorem rationalFourier_logSolution_horizontal
    (A : Matrix ι ι (LaurentPolynomial K)) (a : K) (ha : ∀ n : ℤ, a ≠ (n : K))
    (s : (ι → LaurentPolynomial K) →ₗ[K] L)
    (hs : ∀ v, s (laurentCoordinateOperator v) = logTargetX (s v))
    (q : RationalFourierSpace A →ₗ[F] L)
    (hq : ∀ v, q ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) =
      fourierLogBlockEquiv a ha (s v)) :
    ∀ z, q (rationalFourierDifferentiation A z) = reciprocalLogSeriesDerivative a (q z) := by
  let m := (LinearMap.range (rationalFourierRelation A)).mkQ
  let D := rationalFourierDifferentiation A
  let δ := reciprocalLogSeriesDerivative a
  let f : (ι → LaurentPolynomial F) →ₗ[F] L :=
    { toFun := fun v => q (D (m v)) - δ (q (m v))
      map_add' u v := by
        simp only [D, δ, map_add, logReciprocalDerivative_add]
        abel
      map_smul' c v := by
        simp only [D, δ, map_smul, RingHom.id_apply, rationalFourierDifferentiation_smul, map_add,
          logReciprocalDerivative_smul, smul_sub]
        abel }
  have hf : f = 0 := rationalLaurentVectorMap_linearMap_ext f 0 fun v => by
    change q (D (m (rationalLaurentVectorMap v))) - δ (q (m (rationalLaurentVectorMap v))) = 0
    have hD : D (m (rationalLaurentVectorMap v)) =
        m (rationalLaurentVectorMap (laurentCoordinateOperator v)) :=
      rationalFourierDifferentiation_mk_constantCoefficients A v
    rw [hD, hq (laurentCoordinateOperator v), hq v, hs, fourierLogBlockEquiv_coordinate, sub_self]
  intro z
  obtain ⟨v, rfl⟩ := (LinearMap.range (rationalFourierRelation A)).mkQ_surjective z
  exact sub_eq_zero.mp (LinearMap.congr_fun hf v)

end EValuesFactorization
