import EValuesFactorization.RationalFourierLaurentFrame

/-! Recover the coefficients of a specified Fourier solution from the chosen rational basis. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K ι W : Type*} [Field K] [CharZero K] [Fintype ι]
  [AddCommGroup W] [Module (RatFunc K) W]

local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "P" => S[X]
local notation "E" => RatFunc S

/-- Taking a specified logarithmic coefficient and the corresponding
ramified Laurent coefficient recovers the original Fourier block.
The rational basis change is included in the formula. -/
theorem logCoeff_rationalFourierBasis_ramifiedLogBlock
    (n : ℕ) (hn : n ≠ 0) (basis : Basis ι F W) (z : W) (m k : ℤ)
    (p : P) (g : ι → P) (t : ℕ) :
    letI : Algebra F E := ramifiedFourierAlgebra n hn
    ∀ Q : W →ₗ[F] E, (∀ i, Q (basis i) = stage38_logAmbient (g i)) →
      Q z = ramifiedFourierLogBlock n hn m p →
      (∑ i, ordinaryLaurentExpansion (rationalFourierReciprocal n hn (basis.repr z i)) * (g i).coeff t).coeff
        ((n : ℤ) * k + m) = (p.coeff t).coeff k := by
  letI : Algebra F E := ramifiedFourierAlgebra n hn
  intro Q hg hp
  let e : P →ₐ[K] E := stage38_logAmbient
  let b (i : ι) := ordinaryLaurentExpansion (rationalFourierReciprocal n hn (basis.repr z i))
  have hScalar (i : ι) : ramifiedFourierScalar n hn (basis.repr z i) = e (Polynomial.C (b i)) :=
    ramifiedFourierScalar_ordinaryExpansion n hn (basis.repr z i)
  have hScale (a : F) (w : W) :
      Q (a • w) = ramifiedFourierScalar n hn a * Q w := Q.map_smul a w
  have hExpansion : Q z = e (∑ i, Polynomial.C (b i) * g i) := by
    conv_lhs => rw [← basis.sum_repr z]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hScale, hScalar, hg, map_mul]
  have hPoly : (∑ i, Polynomial.C (b i) * g i) =
      Polynomial.C (single m (1 : K)) * stage38_logRamification n hn p := by
    apply stage38_logAmbient_injective
    exact hExpansion.symm.trans hp
  have hLogCoeff := congrArg (fun f : P => f.coeff t) hPoly
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, stage38_logRamification_coeff] at hLogCoeff
  change (∑ i, b i * (g i).coeff t).coeff ((n : ℤ) * k + m) = _
  rw [hLogCoeff, coeff_single_mul_add, one_mul, stage38_laurentRamification_coeff]

theorem coeff_rationalFourierBasis_ramifiedLogBlock
    (n : ℕ) (hn : n ≠ 0) (basis : Basis ι F W) (z : W) (m k : ℤ)
    (p : P) (g : ι → P) :
    letI : Algebra F E := ramifiedFourierAlgebra n hn
    ∀ Q : W →ₗ[F] E, (∀ i, Q (basis i) = stage38_logAmbient (g i)) →
      Q z = ramifiedFourierLogBlock n hn m p →
      (∑ i, ordinaryLaurentExpansion (rationalFourierReciprocal n hn (basis.repr z i)) * (g i).coeff 0).coeff
        ((n : ℤ) * k + m) = (p.coeff 0).coeff k :=
  logCoeff_rationalFourierBasis_ramifiedLogBlock n hn basis z m k p g 0

end EValuesFactorization
