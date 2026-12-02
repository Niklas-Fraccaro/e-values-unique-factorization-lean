import EValuesFactorization.GaussRationalField
import EValuesFactorization.GenericRationalTaylor
import Mathlib.Analysis.Normed.Field.Instances

/-! Realization of the generic point in the completed Gauss field. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

open UniformSpace.Completion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ≥0}

/-- The complete normed rational function field at the Gauss radius. -/
abbrev CompletedGaussField (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    {r : ℝ≥0} (hr : 0 < r) := UniformSpace.Completion (GaussRationalField K hr)

namespace CompletedGaussField

instance (hr : 0 < r) : NontriviallyNormedField (CompletedGaussField K hr) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm (GaussRationalField K hr)
    exact ⟨↑x, by simpa only [norm_coe] using hx⟩

instance (hr : 0 < r) : IsUltrametricDist (CompletedGaussField K hr) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b => simpa only [← UniformSpace.Completion.coe_add, norm_coe] using
        IsUltrametricDist.norm_add_le_max a b

instance (hr : 0 < r) : Algebra K (CompletedGaussField K hr) :=
  (UniformSpace.Completion.coeRingHom.comp (algebraMap K (GaussRationalField K hr))).toAlgebra

/-- The class of the coordinate `X` in the completed field. -/
def point (hr : 0 < r) : CompletedGaussField K hr := ↑(GaussRationalField.point (K := K) hr)

/-- The class of `X` realizes the Gauss norm at every positive radius. -/
theorem isGaussPoint (hr : 0 < r) : IsGaussPoint (K := K) r (point (K := K) hr) := by
  intro P
  let F : GaussRationalField K hr →ₐ[K] CompletedGaussField K hr :=
    { UniformSpace.Completion.coeRingHom with commutes' := fun _ => rfl }
  have hEval := Polynomial.algHom_eval₂_algebraMap P F (GaussRationalField.point hr)
  have hPoint : F (GaussRationalField.point hr) = point (K := K) hr := rfl
  rw [hPoint] at hEval
  rw [← hEval]
  change ‖(↑(P.eval₂ (algebraMap K (GaussRationalField K hr))
    (GaussRationalField.point hr)) : CompletedGaussField K hr)‖₊ = _
  rw [nnnorm_coe, GaussRationalField.nnnorm_eval₂_point]

end CompletedGaussField

end EValuesFactorization
