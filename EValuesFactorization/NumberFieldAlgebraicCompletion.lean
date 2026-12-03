import EValuesFactorization.AlgebraicCompletion
import EValuesFactorization.FormalLaurentCoefficientBaseChange
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! Extending the normalized finite place to the algebraic ground of the
original torsor preserves all radii of the reflected number-field frames. -/

noncomputable section

open NumberField
open scoped LaurentSeries EValuesFactorization.AlgebraicCompletion

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

scoped instance finitePlacePadicCompletion_proper (v : FinitePlace K) :
    ProperSpace (FinitePlacePadicCompletion v) :=
  FiniteDimensional.proper ℚ_[finitePlaceRationalPrime v] _

/-- The completed algebraic closure of the normalized finite-place completion. -/
abbrev FinitePlaceAlgebraicCompletion (v : FinitePlace K) :=
  AlgebraicCompletion.Coefficients (FinitePlacePadicCompletion v)

/-- Embedding any algebraic extension of the number field into the local
completed algebraic closure, with the original normalized place fixed. -/
def finitePlaceAlgebraicEmbedding (v : FinitePlace K) (k : Type*) [Field k]
    [Algebra K k] [Algebra.IsAlgebraic K k] : k →+* FinitePlaceAlgebraicCompletion v :=
  AlgebraicCompletion.lift (finitePlacePadicEmbedding v)

@[simp] theorem finitePlaceAlgebraicEmbedding_algebraMap (v : FinitePlace K) {k : Type*} [Field k]
    [Algebra K k] [Algebra.IsAlgebraic K k] (x : K) :
    finitePlaceAlgebraicEmbedding v k (algebraMap K k x) =
      algebraMap (FinitePlacePadicCompletion v) (FinitePlaceAlgebraicCompletion v)
        (finitePlacePadicEmbedding v x) :=
  AlgebraicCompletion.lift_algebraMap (finitePlacePadicEmbedding v) x

theorem finitePlaceAlgebraicCompletion_tameRoots (v : FinitePlace K) {m : ℕ}
    (hm : 0 < m) (htame : ¬ finitePlaceRationalPrime v ∣ m) :
    ∀ c : FinitePlaceAlgebraicCompletion v, ∃ b : FinitePlaceAlgebraicCompletion v, b ^ m = c :=
  AlgebraicCompletion.exists_pow_eq_of_tame (K := FinitePlacePadicCompletion v) hm htame

/-- The finite-place matrix and its ambient algebraic representative have
the same common radius for the matrix and its inverse. -/
theorem min_matrixLaurentRadius_finitePlaceAlgebraicEmbedding
    (v : FinitePlace K) {k : Type*} [Field k] [Algebra K k] [Algebra.IsAlgebraic K k]
    {d : ℕ} (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (Z : (Matrix (Fin d) (Fin d) k⸨X⸩)ˣ)
    (hZ : Z.val = Y.val.map (laurentSeriesMap (algebraMap K k))) :
    let e := (laurentSeriesMap (finitePlaceAlgebraicEmbedding v k)).mapMatrix.toMonoidHom
    min (matrixLaurentRadius (Units.map e Z).val) (matrixLaurentRadius ((Units.map e Z)⁻¹).val) =
      min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val) := by
  let j := algebraMap (FinitePlacePadicCompletion v) (FinitePlaceAlgebraicCompletion v)
  let e := (laurentSeriesMap (finitePlaceAlgebraicEmbedding v k)).mapMatrix (m := Fin d) |>.toMonoidHom
  let f := (laurentSeriesMap j).mapMatrix (m := Fin d) |>.toMonoidHom
  have hUnits : Units.map e Z = Units.map f (finitePlaceLaurentUnit v Y) := by
    apply Units.ext
    change Z.val.map (laurentSeriesMap (finitePlaceAlgebraicEmbedding v k)) =
      (finitePlaceLaurentUnit v Y).val.map (laurentSeriesMap j)
    rw [hZ]
    ext i l n : 3
    simp only [Matrix.map_apply, laurentSeriesMap_coeff, finitePlaceLaurentUnit_coeff,
      finitePlaceAlgebraicEmbedding_algebraMap, j]
  change min (matrixLaurentRadius (Units.map e Z).val) (matrixLaurentRadius ((Units.map e Z)⁻¹).val) = _
  rw [hUnits]
  exact min_matrixLaurentRadius_units_map_algebraMap (L := FinitePlaceAlgebraicCompletion v)
    (finitePlaceLaurentUnit v Y)

end EValuesFactorization
