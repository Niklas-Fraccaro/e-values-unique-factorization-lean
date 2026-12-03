import EValuesFactorization.CofinalFactorialHopfStages
import EValuesFactorization.TensorLocalization

/-! Factorial covers of the actual character-kernel stages give factoriality
of the localization of the original value algebra. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

universe u

variable {k B C E : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing B] [IsDomain B] [Algebra k B]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [CommRing E] [IsDomain E] [Algebra B E]
  {Q : ℕ → Type u} [∀ n, CommRing (Q n)] [∀ n, HopfAlgebra k (Q n)]
  [∀ n, Algebra.FiniteType k (Q n)]

set_option maxHeartbeats 850000 in
/-- The unit classification in the original value algebra and factorial Hopf
covers of its finite character kernels imply factoriality of its scalar localization. -/
theorem scalarLocalization_factorial_of_realizedFactorialHopfKernels
    (e : B ⊗[k] C ≃ₐ[B] E)
    (hInj : Injective (algebraMap B E))
    (hUnits : ∀ x : E, IsUnit x → ∃ b : B, algebraMap B E b = x)
    (j : ∀ n, Q n →ₐc[k] C) (hj : ∀ n, Injective (j n))
    (t : ∀ n, Q n →ₐc[k] Q (n + 1)) (hStep : ∀ n, (j (n + 1)).comp (t n) = j n)
    (hCover : ∀ x : C, ∃ n y, j n y = x)
    (hFactorial : ∀ n, ∃ S : Subalgebra k C, (j n : Q n →ₐ[k] C).range ≤ S ∧
      IsFactorialHopfStage (FractionRing B) S) :
    letI : IsDomain (Localization (scalarDenominators (algebraMap B E))) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ (scalarDenominators_le_nonZeroDivisors hInj)
    UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B E))) := by
  letI : IsDomain (Localization (scalarDenominators (algebraMap B E))) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (scalarDenominators_le_nonZeroDivisors hInj)
  have hC : ∀ u : Cˣ, ∃ c : k, algebraMap k C c = (u : C) := by
    apply constantUnits_of_scalarTensor (K := B)
    intro u
    obtain ⟨b, hb⟩ := hUnits (e u) (u.isUnit.map e.toAlgHom)
    refine ⟨b, e.injective ?_⟩
    rw [e.commutes, hb]
  let A (n : ℕ) := (j n : Q n →ₐ[k] C).range
  have hA (n : ℕ) : Algebra.FiniteType k (A n) :=
    (inferInstance : Algebra.FiniteType k (Q n)).equiv (AlgEquiv.ofInjective _ (hj n))
  have hMono : Monotone A := monotone_nat_of_le_succ (fun n => by
    rintro x ⟨y, rfl⟩
    exact ⟨t n y, DFunLike.congr_fun (hStep n) y⟩)
  have hAll (x : C) : ∃ n, x ∈ A n := by
    obtain ⟨n, y, hy⟩ := hCover x
    exact ⟨n, y, hy⟩
  have h := uniqueFactorizationMonoid_tensor_of_realizedFactorialHopfStages_of_constantUnits
    A hA hMono hAll hFactorial hC
  letI : IsDomain (FractionRing B ⊗[k] C) := tensorProduct_isDomain_of_isAlgClosed
  exact (scalarLocalizationTensorEquiv e).symm.toMulEquiv.uniqueFactorizationMonoid h

end

end EValuesFactorization
