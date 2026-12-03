import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Two independent tensor equalizer conditions restrict both factors. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

universe u

variable {k S V : Type u} [Field k] [AddCommGroup S] [Module k S]
  [AddCommGroup V] [Module k V]

/-- Over a field, tensors killed by a linear map in each of their two
factors come from the tensor square of its kernel. -/
theorem exists_tensor_of_two_equalizer_conditions
    (D : Submodule k S) (F : S →ₗ[k] V) (hD : LinearMap.ker F = D)
    {z : S ⊗[k] S} (hR : F.rTensor S z = 0) (hL : F.lTensor S z = 0) :
    ∃ w : D ⊗[k] D, TensorProduct.map D.subtype D.subtype w = z := by
  have hExact : Exact D.subtype F := by
    intro x
    change x ∈ LinearMap.ker F ↔ x ∈ Set.range D.subtype
    rw [hD]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.prop⟩
  have hER := Module.Flat.rTensor_exact (M := S) hExact
  obtain ⟨y, hy⟩ := (hER z).mp hR
  have hComm : (F.lTensor S).comp (D.subtype.rTensor S) =
      (D.subtype.rTensor V).comp (F.lTensor D) := TensorProduct.ext' fun _ _ => rfl
  have hY : F.lTensor D y = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := V) D.subtype Subtype.val_injective
    rw [map_zero, ← LinearMap.comp_apply, ← hComm, LinearMap.comp_apply, hy]
    exact hL
  have hEL := Module.Flat.lTensor_exact (M := D) hExact
  obtain ⟨w, hw⟩ := (hEL y).mp hY
  refine ⟨w, ?_⟩
  have hMap : TensorProduct.map D.subtype D.subtype =
      (D.subtype.rTensor S).comp (D.subtype.lTensor D) := TensorProduct.ext' fun _ _ => rfl
  rw [hMap, LinearMap.comp_apply, hw, hy]

end

end EValuesFactorization
