import EValuesFactorization.FourierRadiusDefectBudget
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! The local radius of a Laurent function and its shifted ordinary Borel series. -/

namespace EValuesFactorization

noncomputable section

open HahnSeries NumberField
open scoped LaurentSeries PowerSeries ENNReal

variable {K : Type*} [Field K] [NumberField K]

/-- At any finite place, the factorial defect of a Laurent series equals
the unit-radius defect of the ordinary Borel series of any of its tails. -/
theorem finitePlace_laurentTail_defect_eq_borel
    (v : FinitePlace K) (f : LaurentSeries K) (s : ℤ) :
    let L := FinitePlacePadicCompletion v
    let e := finitePlacePadicEmbedding v
    let a (n : ℕ) := e ((n.factorial : K) * f.coeff (s + (n : ℤ)))
    fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
      (powerSeriesRadius (laurentPowerTail (laurentSeriesMap e f) 0)) =
    fourierOrdinaryRadiusDefect 1
      (powerSeriesRadius (PowerSeries.mk a : PowerSeries L)) := by
  let L := FinitePlacePadicCompletion v
  let e := finitePlacePadicEmbedding v
  let a (n : ℕ) := e ((n.factorial : K) * f.coeff (s + (n : ℤ)))
  let p := finitePlaceRationalPrime v
  change fourierOrdinaryRadiusDefect (padicFactorialRadius p)
      (powerSeriesRadius (laurentPowerTail (laurentSeriesMap e f) 0)) =
    fourierOrdinaryRadiusDefect 1 (powerSeriesRadius (PowerSeries.mk a : PowerSeries L))
  rw [powerSeriesRadius_laurentPowerTail _ 0 s]
  have hCoeff (n : ℕ) : (laurentSeriesMap e f).coeff (s + (n : ℤ)) = a n / (n.factorial : L) := by
    rw [laurentSeriesMap_coeff, show a n = (n.factorial : L) * e (f.coeff (s + (n : ℤ))) by
      simp only [a, map_mul, map_natCast]]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).symm
  change fourierOrdinaryRadiusDefect (padicFactorialRadius p)
      (FormalMultilinearSeries.ofScalars L (fun n =>
        PowerSeries.coeff L n (laurentPowerTail (laurentSeriesMap e f) s))).radius =
    fourierOrdinaryRadiusDefect 1
      (FormalMultilinearSeries.ofScalars L (fun n => PowerSeries.coeff L n (PowerSeries.mk a))).radius
  simpa only [laurentPowerTail, PowerSeries.coeff_mk, hCoeff] using
    fourierOrdinaryRadiusDefect_factorial_normalization p a

end

end EValuesFactorization
