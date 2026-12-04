import EValuesFactorization.CompatibleKernelProductTower
import EValuesFactorization.CompatibleReductiveQuotientTower

/-! Compatible tensor products of reductive quotients and their unipotent kernels. -/

namespace EValuesFactorization.UnitriangularKernelQuotient

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : ℕ → Type u} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k (H n)]

set_option maxHeartbeats 1300000 in
/-- Choose product charts for the same reductive quotients and dominant
kernel transitions, retaining the unitriangular presentations. -/
theorem exists_products_of_dominant_tower
    (i : ∀ n, H n →ₐc[k] H (n + 1)) (Q : ∀ n, UnitriangularKernelQuotient k (H n))
    (hDominant : ∀ n, (Q n).HasDominantKernelTransition (Q (n + 1)) (i n)) :
    letI : ∀ n, HopfAlgebra k (Q n).base := fun n => (Q n).isHopf.hopfAlgebra
    let q := fun n => (Q n).projection
    let K := fun n => H n ⧸ hopfKernelIdeal (q n)
    letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (q n)).quotientHopf
    ∃ (r : ∀ n, (Q n).base →ₐc[k] (Q (n + 1)).base)
      (hSquare : ∀ n, (i n).comp (q n) = (q (n + 1)).comp (r n)) (d : ℕ → ℕ),
      (∀ n, Injective (r n)) ∧
      (∀ n, Injective (hopfKernelMap (q n) (q (n + 1)) (i n) (r n) (hSquare n))) ∧
      (∀ n, Nonempty (UnitriangularHopfPresentation k (K n) (d n))) ∧
      ∃ (e : ∀ n, H n ≃ₐ[k] (Q n).base ⊗[k] K n),
        (∀ n (x : (Q n).base), e n (q n x) = x ⊗ₜ[k] (1 : K n)) ∧
        ∀ n, (Algebra.TensorProduct.map (r n : (Q n).base →ₐ[k] (Q (n + 1)).base)
          (hopfKernelMap (q n) (q (n + 1)) (i n) (r n) (hSquare n) : K n →ₐ[k] K (n + 1))).comp
          (e n).toAlgHom = (e (n + 1)).toAlgHom.comp (i n : H n →ₐ[k] H (n + 1)) := by
  letI : ∀ n, HopfAlgebra k (Q n).base := fun n => (Q n).isHopf.hopfAlgebra
  let q := fun n => (Q n).projection
  let K := fun n => H n ⧸ hopfKernelIdeal (q n)
  letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (q n)).quotientHopf
  letI : ∀ n, Algebra.FiniteType k (Q n).base := fun n => (Q n).finiteType
  have hTransition : ∀ n, ∃ (r : (Q n).base →ₐc[k] (Q (n + 1)).base)
      (h : (i n).comp (q n) = (q (n + 1)).comp r),
      Injective r ∧ Injective (hopfKernelMap (q n) (q (n + 1)) (i n) r h) := hDominant
  choose r hSquare hr hKernel using hTransition
  have hPresentation : ∀ n, ∃ d : ℕ, Nonempty (UnitriangularHopfPresentation k (K n) d) :=
    fun n => (Q n).unitriangular
  choose d hP using hPresentation
  let P (n : ℕ) := (hP n).some
  obtain ⟨e, he, hComp⟩ := exists_compatible_unitriangularKernel_products
    (fun n => (Q n).base) H q (fun n => (Q n).projection_injective) i r hSquare d P hKernel
  exact ⟨r, hSquare, d, hr, hKernel, hP, e, he, hComp⟩

end

end EValuesFactorization.UnitriangularKernelQuotient
