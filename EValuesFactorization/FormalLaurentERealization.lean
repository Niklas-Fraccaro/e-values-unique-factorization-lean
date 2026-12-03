import EValuesFactorization.FormalEFunctionRealization
import EValuesFactorization.StrictFrobeniusAlgebra
import EValuesFactorization.WideLaurentTaylor
import WideE.KummerCoordinates

/-! Actual Laurent E-functions with the prescribed formal Laurent expansion. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial HahnSeries
open scoped WideE LaurentSeries

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀

theorem wideLaurentTaylor_laurentPolynomial (p : R₀) :
    wideLaurentTaylor (puncturedLaurentEmbedding p) = laurentPolynomialToSeries p := by
  let t : WidePunctured →ₐ[k₀] LaurentSeries k₀ := wideLaurentTaylor
  have h : t.comp puncturedLaurentEmbedding = laurentPolynomialToSeries := by
    apply WideE.laurentAlgHom_ext
    exact wideLaurentTaylor_coordinate.trans (laurentPolynomialToSeries_single 1 1).symm
  exact DFunLike.congr_fun h p

/-- The formal Laurent series with a specified pole bound and factorial coefficients. -/
def factorialLaurentSeries (n : ℕ) (a : ℕ → k₀) : LaurentSeries k₀ :=
  single (-(n : ℤ)) (1 : k₀) * ofPowerSeries ℤ k₀
    (PowerSeries.mk fun j => a j / (j.factorial : k₀))

private theorem wideLaurentTaylor_factorialLaurentSeries {f : ℂ → ℂ}
    (hf : IsWideEFunction f) (n : ℕ) {a : ℕ → k₀} (ha : HasFactorialExpansion f a) :
    wideLaurentTaylor ((T (-(n : ℤ)) : R₀) • restrictWide hf) = factorialLaurentSeries n a := by
  rw [Algebra.smul_def, map_mul, wideLaurentTaylor_restrictWide_factorial hf ha]
  change wideLaurentTaylor (puncturedLaurentEmbedding (T (-(n : ℤ)))) * _ = _
  rw [wideLaurentTaylor_laurentPolynomial]
  have h : laurentPolynomialToSeries (T (-(n : ℤ)) : R₀) = single (-(n : ℤ)) (1 : k₀) :=
    laurentPolynomialToSeries_single (-(n : ℤ)) 1
  change laurentPolynomialToSeries (T (-(n : ℤ)) : R₀) * _ = factorialLaurentSeries n a
  rw [h]
  rfl

/-- Arithmetic recognition of a formal Laurent prefactor in the strict class. -/
theorem exists_strictLaurentEFunction_of_formal (n : ℕ) (a : ℕ → k₀)
    (ha : HasStrictEArithmetic a) (hODE : HasFormalFactorialODE a) :
    ∃ f : strictInWideLaurent, wideLaurentTaylor f.val = factorialLaurentSeries n a := by
  obtain ⟨f, hf, hs⟩ := exists_strictEFunction_of_formal a ha hODE
  let hw := isWideEFunction_of_strict hf
  let u := (T (-(n : ℤ)) : R₀) • restrictWide hw
  have hu : u ∈ strictInWideLaurent := by
    change HasStrictNumerator u.val
    refine ⟨f, hf, n, fun z => ?_⟩
    change puncturedEvaluation z ((T (-(n : ℤ)) : R₀) • restrictWide hw) = f z / (z : ℂ) ^ n
    rw [puncturedEvaluation_smul, eval₂_T, zpow_neg, Units.val_inv_eq_inv_val,
      zpow_natCast, Units.val_pow_eq_pow_val, puncturedEvaluation_apply,
      restrictWide_apply, div_eq_mul_inv, mul_comm]
  exact ⟨⟨u, hu⟩, wideLaurentTaylor_factorialLaurentSeries hw n hs⟩

/-- Arithmetic recognition of a formal Laurent prefactor in the wide class. -/
theorem exists_wideLaurentEFunction_of_formal (n : ℕ) (a : ℕ → k₀)
    (ha : HasWideEArithmetic a) (hODE : HasFormalFactorialODE a) :
    ∃ f : (⊤ : Subalgebra R₀ WidePunctured), wideLaurentTaylor f.val = factorialLaurentSeries n a := by
  obtain ⟨f, hf, hs⟩ := exists_wideEFunction_of_formal a ha hODE
  let u := (T (-(n : ℤ)) : R₀) • restrictWide hf
  exact ⟨⟨u, Algebra.mem_top⟩, wideLaurentTaylor_factorialLaurentSeries hf n hs⟩

end EValuesFactorization
