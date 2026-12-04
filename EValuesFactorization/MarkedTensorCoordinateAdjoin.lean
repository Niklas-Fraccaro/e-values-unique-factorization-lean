import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-! Generators for a marked finite coordinate image remain the named
generators after scalar extension and application of the global chart. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

variable {k B H C A : Type*} [CommRing k] [CommRing B] [CommRing H]
  [CommRing C] [CommRing A] [Algebra k B] [Algebra k H] [Algebra k C]
  [Algebra k A] [Algebra B A] [IsScalarTower k B A]

/-- In the global chart, the scalar extension of an embedded stage
is generated over the coefficient algebra by the same named right
coordinates. -/
theorem range_tensorStage_eq_adjoin_markedRightCoordinates
    {ι : Type*} (e : B ⊗[k] C →ₐ[B] A) (f : H →ₐ[k] C)
    (x : ι → C) (hGen : f.range = Algebra.adjoin k (Set.range x)) :
    (e.comp (Algebra.TensorProduct.map (AlgHom.id B B) f)).range =
      Algebra.adjoin B (Set.range fun i => e ((1 : B) ⊗ₜ[k] x i)) := by
  let g := e.comp (Algebra.TensorProduct.map (AlgHom.id B B) f)
  let s : C →ₐ[k] A := (e.restrictScalars k).comp Algebra.TensorProduct.includeRight
  let D := Algebra.adjoin B (Set.range fun i => e ((1 : B) ⊗ₜ[k] x i))
  have hD : Algebra.adjoin k (Set.range x) ≤ (D.restrictScalars k).comap s := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hRight (h : H) : g ((1 : B) ⊗ₜ[k] h) ∈ D := by
    change e ((1 : B) ⊗ₜ[k] f h) ∈ D
    exact hD (hGen ▸ (show f h ∈ f.range from ⟨h, rfl⟩))
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨z, rfl⟩
    change g z ∈ D
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact D.zero_mem
    | add z w hz hw => rw [map_add]; exact D.add_mem hz hw
    | tmul b h =>
      have he : b ⊗ₜ[k] h = b • ((1 : B) ⊗ₜ[k] h) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, Algebra.smul_def, map_mul, g.commutes]
      exact D.mul_mem (D.algebraMap_mem b) (hRight h)
  · rintro _ ⟨i, rfl⟩
    have hx : x i ∈ f.range := hGen.symm ▸ Algebra.subset_adjoin ⟨i, rfl⟩
    obtain ⟨h, hh⟩ := hx
    exact ⟨(1 : B) ⊗ₜ[k] h, congrArg (fun y : C => e ((1 : B) ⊗ₜ[k] y)) hh⟩

end

end EValuesFactorization
