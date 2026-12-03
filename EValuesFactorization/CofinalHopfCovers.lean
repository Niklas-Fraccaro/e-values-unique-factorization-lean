import EValuesFactorization.FiniteKernelLiftUniqueness
import EValuesFactorization.HopfKernelPrimeStages

/-! Realized finite-kernel covers form a compatible cofinal tower in the original coordinate algebra. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k C : Type u} [Field k] [IsAlgClosed k]
  [CommRing C] [IsDomain C] [HopfAlgebra k C]
  (A P : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, HopfAlgebra k (A n)]
  [∀ n, CommRing (P n)] [∀ n, HopfAlgebra k (P n)]
  (a : ∀ {i j : ℕ}, i ≤ j → A i →ₐc[k] A j)
  (p : ∀ {i j : ℕ}, i ≤ j → P i →ₐc[k] P j)
  (π : ∀ n, A n →ₐc[k] P n) [∀ n, Module.Finite k (P n ⧸ hopfKernelIdeal (π n))]
  (j : ∀ n, A n →ₐc[k] C)

/-- Local realizations of the finite-kernel lifts become compatible by
uniqueness over the finite kernels. Their images exhaust the same algebra. -/
theorem exists_cofinalHopfCoverEmbeddings
    (hSquare : ∀ {n m : ℕ} (h : n ≤ m), (p h).comp (π n) = (π m).comp (a h))
    (hj : ∀ {n m : ℕ} (h : n ≤ m), (j m).comp (a h) = j n)
    (hCover : ∀ x : C, ∃ n y, j n y = x)
    (hLift : ∀ n, ∃ (m : ℕ) (h : n ≤ m) (l : P n →ₐc[k] A m),
      Injective ((j m).comp l) ∧ l.comp (π n) = a h) :
    ∃ e : ∀ n, P n →ₐc[k] C, (∀ n, Injective (e n)) ∧ (∀ x : C, ∃ n y, e n y = x) ∧
      (∀ n, (e n).comp (π n) = j n) ∧
      ∀ {n m : ℕ} (h : n ≤ m), (e m).comp (p h) = e n := by
  choose m hm l hinj hl using hLift
  let e (n : ℕ) := (j (m n)).comp (l n)
  have he (n : ℕ) : (e n).comp (π n) = j n := by
    change ((j (m n)).comp (l n)).comp (π n) = j n
    rw [BialgHom.comp_assoc, hl, hj]
  refine ⟨e, hinj, ?_, he, ?_⟩
  · intro x
    obtain ⟨n, y, rfl⟩ := hCover x
    exact ⟨n, π n y, DFunLike.congr_fun (he n) y⟩
  · intro n m h
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel (π n)
    rw [BialgHom.comp_assoc, hSquare h, ← BialgHom.comp_assoc, he, hj, he]

/-- If the finite covers are realized at later actual stages, their
factoriality and integral transition kernels suffice for the original union. -/
theorem uniqueFactorizationMonoid_tensor_of_cofinalHopfCovers
    {K : Type u} [Field K] [Algebra k K]
    [∀ n, IsDomain (P n)] [∀ n, Algebra.FiniteType k (P n)]
    (hSquare : ∀ {n m : ℕ} (h : n ≤ m), (p h).comp (π n) = (π m).comp (a h))
    (hj : ∀ {n m : ℕ} (h : n ≤ m), (j m).comp (a h) = j n)
    (hCover : ∀ x : C, ∃ n y, j n y = x)
    (hLift : ∀ n, ∃ (m : ℕ) (h : n ≤ m) (l : P n →ₐc[k] A m),
      Injective ((j m).comp l) ∧ l.comp (π n) = a h)
    (hKernel : ∀ {n m : ℕ} (h : n ≤ m), IsDomain (P m ⧸ hopfKernelIdeal (p h)))
    (hFactorial : ∀ n, UniqueFactorizationMonoid (K ⊗[k] P n)) :
    UniqueFactorizationMonoid (K ⊗[k] C) := by
  obtain ⟨e, he, hAll, _, hComp⟩ :=
    exists_cofinalHopfCoverEmbeddings A P a p π j @hSquare @hj hCover hLift
  exact uniqueFactorizationMonoid_tensorUnion_of_integralKernelTransitions P
    (fun n => (e n : P n →ₐ[k] C)) he hAll @p
    (fun {n _} h => congrArg (fun w : P n →ₐc[k] C => (w : P n →ₐ[k] C)) (hComp h))
    @hKernel hFactorial

end

end EValuesFactorization
