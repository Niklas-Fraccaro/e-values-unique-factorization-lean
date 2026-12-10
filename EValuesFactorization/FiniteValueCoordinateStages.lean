import EValuesFactorization.FiniteTensorSupport
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-! Finite polynomial and group coordinates, with their original embeddings. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

variable {k C J I : Type} [Field k] [CommRing C] [Algebra k C]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 850000

/-- Restrict the polynomial variables and group factors simultaneously. -/
def finiteValueCoordinateMap (F : I → Subalgebra k C) (s : Finset J) (t : Finset I) :
    (MvPolynomial s k ⊗[k] (⨂[k] i : t, F i.val)) →ₐ[k] (MvPolynomial J k ⊗[k] C) :=
  Algebra.TensorProduct.map (MvPolynomial.rename (R := k) Subtype.val)
    (finiteSupportMultiplication F t)

theorem finiteValueCoordinateMap_injective (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (s : Finset J) (t : Finset I) : Injective (finiteValueCoordinateMap F s t) := by
  let l := MvPolynomial.rename (R := k) (fun x : s => x.val)
  let r := finiteSupportMultiplication F t
  have h : (finiteValueCoordinateMap F s t).toLinearMap = TensorProduct.map l.toLinearMap r.toLinearMap :=
    TensorProduct.ext' (fun _ _ => rfl)
  change Injective (finiteValueCoordinateMap F s t).toLinearMap
  rw [h]
  have hl : Injective l := MvPolynomial.rename_injective _ Subtype.val_injective
  have hr : Injective r := hF.injective t
  letI : Module.Free k (⨂[k] i : t, F i.val) := Module.Free.of_divisionRing k _
  exact TensorProduct.map_injective_of_flat_flat l.toLinearMap r.toLinearMap hl hr

/-- The smaller chart maps into the larger one by including its variables and factors. -/
theorem finiteValueCoordinateMap_comp (F : I → Subalgebra k C)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    (finiteValueCoordinateMap F s' t').comp
      (Algebra.TensorProduct.map (MvPolynomial.rename (R := k) (fun j : s => (⟨j.val, hs j.property⟩ : s')))
        (finiteSupportInclusion F ht)) = finiteValueCoordinateMap F s t := by
  unfold finiteValueCoordinateMap
  rw [← Algebra.TensorProduct.map_comp, MvPolynomial.rename_comp_rename, finiteSupportMultiplication_comp_inclusion]
  rfl

theorem finiteValueCoordinateMap_range_mono (F : I → Subalgebra k C)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    (finiteValueCoordinateMap F s t).range ≤ (finiteValueCoordinateMap F s' t').range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, AlgHom.congr_fun (finiteValueCoordinateMap_comp F hs ht) x⟩

/-- The ranges of the finite charts exhaust the full polynomial and group tensor. -/
theorem finiteValueCoordinateMap_cover (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (s : ℕ → Finset J) (t : ℕ → Finset I) (hs : Monotone s) (ht : Monotone t)
    (hJ : ∀ u : Finset J, ∃ n, u ⊆ s n) (hI : ∀ u : Finset I, ∃ n, u ⊆ t n)
    (x : MvPolynomial J k ⊗[k] C) : ∃ n, x ∈ (finiteValueCoordinateMap F (s n) (t n)).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Subalgebra.zero_mem _⟩
  | tmul p c =>
    obtain ⟨u, q, rfl⟩ := MvPolynomial.exists_finset_rename p
    obtain ⟨v, d, rfl⟩ := hF.exhaustive c
    obtain ⟨n, hn⟩ := hJ u
    obtain ⟨m, hm⟩ := hI v
    exact ⟨max n m, finiteValueCoordinateMap_range_mono F
      (hn.trans (hs (le_max_left n m))) (hm.trans (ht (le_max_right n m)))
      ⟨q ⊗ₜ[k] d, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    let l := max n m
    exact ⟨l, Subalgebra.add_mem _
      (finiteValueCoordinateMap_range_mono F (hs (le_max_left n m)) (ht (le_max_left n m)) hn)
      (finiteValueCoordinateMap_range_mono F (hs (le_max_right n m)) (ht (le_max_right n m)) hm)⟩

end

end EValuesFactorization
