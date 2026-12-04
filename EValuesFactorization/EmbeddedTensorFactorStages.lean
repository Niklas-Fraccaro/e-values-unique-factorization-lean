import EValuesFactorization.FiniteTensorBaseChange

/-! Stable coordinate factors are indexed by their actual subalgebras in
the union. Each finite set of factors occurs together in a finite stage. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

universe u v

variable {k C : Type u} [CommRing k] [CommRing C] [Algebra k C] {I : ℕ → Type v}

/-- The factors occurring in the embedded stage products. -/
def EmbeddedFactor (S : ∀ n, I n → Subalgebra k C) : Type u :=
  { A : Subalgebra k C // ∃ n i, S n i = A }

namespace EmbeddedFactor

variable (S : ∀ n, I n → Subalgebra k C)

/-- Identify a finite stage's factors with their images in the common union. -/
def ofStage (n : ℕ) (i : I n) : EmbeddedFactor S :=
  ⟨S n i, n, i, rfl⟩

theorem ofStage_injective (n : ℕ) (hS : Injective (S n)) : Injective (ofStage S n) :=
  fun _ _ h => hS (congrArg Subtype.val h)

/-- The same factor in the next stage gives the same index in the union. -/
theorem ofStage_eq_of_eq {n m : ℕ} {i : I n} {j : I m} (h : S n i = S m j) :
    ofStage S n i = ofStage S m j :=
  Subtype.ext h

/-- Any finite set of indices is contained in the factors of one stage,
provided every factor survives each transition. -/
theorem exists_stage_for_finset (hStep : ∀ n i, ∃ j, S (n + 1) j = S n i)
    (s : Finset (EmbeddedFactor S)) :
    ∃ n, ∀ a ∈ s, a ∈ Set.range (ofStage S n) := by
  classical
  have hMono : Monotone (fun n => Set.range (ofStage S n)) := by
    apply monotone_nat_of_le_succ
    intro n a ha
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := hStep n i
    exact ⟨j, ofStage_eq_of_eq S hj⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, i, hi⟩ := a.property
    refine ⟨max n m, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hs
    · exact hMono (le_max_left n m) ⟨i, Subtype.ext hi⟩
    · exact hMono (le_max_right n m) (hm b hs)

end EmbeddedFactor

variable {D : ℕ → Type u} [∀ n, CommRing (D n)] [∀ n, Algebra k (D n)]
  {A : ∀ n, I n → Type u} [∀ n i, CommRing (A n i)] [∀ n i, Algebra k (A n i)]
  {n : ℕ} [Fintype (I n)] [DecidableEq (I n)]

/-- Transport a stage product chart to its embedded factor subalgebras,
keeping the actual multiplication into the ambient ring. -/
theorem exists_finiteTensorChart_of_embeddedFactors
    (v : D n →ₐ[k] C) (hv : Injective v) (E : (⨂[k] i, A n i) ≃ₐ[k] D n)
    (hSingle : ∀ i, Injective (PiTensorProduct.singleAlgHom (R := k) (A := A n) i)) :
    let l (i : I n) := v.comp (E.toAlgHom.comp (PiTensorProduct.singleAlgHom i))
    let S (i : I n) := (l i).range
    ∃ e : (⨂[k] i, S i) ≃ₐ[k] D n,
      v.comp e.toAlgHom = finiteTensorLift (fun i => (S i).val) := by
  let l (i : I n) : A n i →ₐ[k] C := v.comp (E.toAlgHom.comp (PiTensorProduct.singleAlgHom i))
  let S (i : I n) := (l i).range
  let e (i : I n) : A n i ≃ₐ[k] S i :=
    AlgEquiv.ofInjective (l i) (hv.comp (E.injective.comp (hSingle i)))
  let f := (finiteTensorCongr fun i => (e i).symm).trans E
  refine ⟨f, ?_⟩
  apply PiTensorProduct.algHom_ext
  intro i
  apply AlgHom.ext
  intro x
  change v (E ((finiteTensorCongr fun j => (e j).symm) (PiTensorProduct.singleAlgHom i x))) =
    finiteTensorLift (fun j => (S j).val) (PiTensorProduct.singleAlgHom i x)
  rw [finiteTensorCongr_single, finiteTensorLift_single]
  change l i ((e i).symm x) = (x : C)
  exact congrArg Subtype.val ((e i).apply_symm_apply x)

end

end EValuesFactorization
