import EValuesFactorization.ActualHopfSubalgebraMaps

/-! A directed union of literal Hopf images inherits its structure
from the ambient Hopf algebra. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C]
  {S : ℕ → Type u} [∀ n, CommRing (S n)] [∀ n, HopfAlgebra k (S n)]
  (e : ∀ n, S n →ₐc[k] C)

/-- The literal monotone union of the images is Hopf. Every comultiplication
comes from the single stage that contains the element. -/
theorem isHopfSubalgebra_iSup_hopfRanges
    (hMono : Monotone fun n => (e n : S n →ₐ[k] C).range) :
    IsHopfSubalgebra (⨆ n, (e n : S n →ₐ[k] C).range) := by
  let Q (n : ℕ) := (e n : S n →ₐ[k] C).range
  let R := ⨆ n, Q n
  have hMem (x : R) : ∃ n, (x : C) ∈ Q n := by
    have hx := x.property
    change (x : C) ∈ (↑(⨆ n, Q n) : Set C) at hx
    rw [Subalgebra.coe_iSup_of_directed hMono.directed_le] at hx
    exact Set.mem_iUnion.mp hx
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := hMem x
    let φ := Subalgebra.inclusion (le_iSup Q n)
    let hQ := isHopfSubalgebra_bialgHom_range (e n)
    obtain ⟨z, hz⟩ := hQ.comul ⟨x.val, hn⟩
    refine ⟨Algebra.TensorProduct.map φ φ z, ?_⟩
    change ((Algebra.TensorProduct.map R.val R.val).comp (Algebra.TensorProduct.map φ φ)) z = _
    rw [← Algebra.TensorProduct.map_comp]
    exact hz
  · intro x
    obtain ⟨n, hn⟩ := hMem x
    exact le_iSup Q n ((isHopfSubalgebra_bialgHom_range (e n)).antipode ⟨x.val, hn⟩)

/-- The stage embeddings into the Hopf union keep the original
ambient coordinates, cover the union, and commute with every marked
transition. -/
theorem exists_hopfEmbeddings_in_iSup_hopfRanges
    (a : ∀ {n m : ℕ}, n ≤ m → S n →ₐc[k] S m)
    (he : ∀ n, Injective (e n))
    (hComp : ∀ {n m : ℕ} (h : n ≤ m), (e m).comp (a h) = e n) :
    let R := ⨆ n, (e n : S n →ₐ[k] C).range
    ∃ hR : IsHopfSubalgebra R,
      letI : HopfAlgebra k R := hR.hopfAlgebra
      ∃ (l : ∀ n, S n →ₐc[k] R),
        (∀ n, Injective (l n) ∧ hR.bialgHom.comp (l n) = e n) ∧
        (∀ x : R, ∃ n y, l n y = x) ∧
        ∀ {n m : ℕ} (h : n ≤ m), (l m).comp (a h) = l n := by
  let Q (n : ℕ) := (e n : S n →ₐ[k] C).range
  let R := ⨆ n, Q n
  have hMono : Monotone Q := by
    intro n m h x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨a h y, DFunLike.congr_fun (hComp h) y⟩
  let hR := isHopfSubalgebra_iSup_hopfRanges e hMono
  letI : HopfAlgebra k R := hR.hopfAlgebra
  let l (n : ℕ) := bialgHom_codRestrictHopfSubalgebra (e n) hR fun x =>
    le_iSup Q n ⟨x, rfl⟩
  have hMarked (n : ℕ) : hR.bialgHom.comp (l n) = e n := BialgHom.ext fun _ => rfl
  have hInjective (n : ℕ) : Injective (l n) := fun x y h =>
    he n (congrArg (fun z : R => (z : C)) h)
  refine ⟨hR, l, fun n => ⟨hInjective n, hMarked n⟩, ?_, ?_⟩
  · intro x
    have hx := x.property
    change (x : C) ∈ (↑(⨆ n, Q n) : Set C) at hx
    rw [Subalgebra.coe_iSup_of_directed hMono.directed_le] at hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy⟩ := hn
    exact ⟨n, y, Subtype.ext hy⟩
  · intro n m h
    apply BialgHom.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (hComp h) x

end

end EValuesFactorization
