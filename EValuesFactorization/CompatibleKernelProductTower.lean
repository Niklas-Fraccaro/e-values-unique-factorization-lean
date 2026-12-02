import EValuesFactorization.CompatibleKernelSections
import EValuesFactorization.KernelTorsorProduct

/-! Compatible products with the actual unitriangular kernels in a countable tower. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 1300000 in
/-- A tower of actual quotient squares with unitriangular kernels and
injective kernel transitions has compatible quotient-kernel product charts. -/
theorem exists_compatible_unitriangularKernel_products
    (Q H : ℕ → Type u) [∀ n, CommRing (Q n)] [∀ n, HopfAlgebra k (Q n)]
    [∀ n, Algebra.FiniteType k (Q n)] [∀ n, CommRing (H n)] [∀ n, IsDomain (H n)]
    [∀ n, HopfAlgebra k (H n)] [∀ n, Algebra.FiniteType k (H n)]
    (q : ∀ n, Q n →ₐc[k] H n) (hq : ∀ n, Injective (q n))
    (i : ∀ n, H n →ₐc[k] H (n + 1)) (r : ∀ n, Q n →ₐc[k] Q (n + 1))
    (hSquare : ∀ n, (i n).comp (q n) = (q (n + 1)).comp (r n))
    (w : ℕ → ℕ)
    (P : ∀ n, letI := (hopfKernelIdeal_isHopf (q n)).quotientHopf
      UnitriangularHopfPresentation k (H n ⧸ hopfKernelIdeal (q n)) (w n))
    (hKernel : ∀ n, letI := (hopfKernelIdeal_isHopf (q n)).quotientHopf
      letI := (hopfKernelIdeal_isHopf (q (n + 1))).quotientHopf
      Injective (hopfKernelMap (q n) (q (n + 1)) (i n) (r n) (hSquare n))) :
    ∃ (e : ∀ n, H n ≃ₐ[k] Q n ⊗[k] (H n ⧸ hopfKernelIdeal (q n))),
      (∀ n (x : Q n), e n (q n x) = x ⊗ₜ[k] (1 : H n ⧸ hopfKernelIdeal (q n))) ∧
      ∀ n, let K := H n ⧸ hopfKernelIdeal (q n)
        let L := H (n + 1) ⧸ hopfKernelIdeal (q (n + 1))
        letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf (q n)).quotientHopf
        letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf (q (n + 1))).quotientHopf
        let F := hopfKernelMap (q n) (q (n + 1)) (i n) (r n) (hSquare n)
        (Algebra.TensorProduct.map (r n : Q n →ₐ[k] Q (n + 1)) (F : K →ₐ[k] L)).comp
          (e n).toAlgHom = (e (n + 1)).toAlgHom.comp (i n : H n →ₐ[k] H (n + 1)) := by
  have hFlat (n : ℕ) : letI : Algebra (Q n) (H n) := (q n : Q n →ₐ[k] H n).toRingHom.toAlgebra
      Module.FaithfullyFlat (Q n) (H n) :=
    affineGroupQuotient_faithfullyFlat (q n) (hq n)
  let Sections (n : ℕ) :=
    {σ : H n →ₐ[k] Q n // σ.comp (q n : Q n →ₐ[k] H n) = AlgHom.id k (Q n)}
  have hInitial : Nonempty (Sections 0) := by
    let b : Q 0 →ₐ[k] H 0 := q 0
    letI : Algebra (Q 0) (H 0) := b.toRingHom.toAlgebra
    letI : IsScalarTower k (Q 0) (H 0) := IsScalarTower.of_algHom b
    letI := (hopfKernelIdeal_isHopf (q 0)).quotientHopf
    obtain ⟨s⟩ := unitriangularTorsor_has_section (regularKernelTorsor (q 0) (hFlat 0)) (P 0)
    exact ⟨⟨s.restrictScalars k, AlgHom.ext fun x => s.commutes x⟩⟩
  have hNext (n : ℕ) (s : Sections n) :
      ∃ s' : Sections (n + 1), s'.val.comp (i n : H n →ₐ[k] H (n + 1)) =
        (r n : Q n →ₐ[k] Q (n + 1)).comp s.val := by
    obtain ⟨t, ht, hComp⟩ := exists_compatible_unitriangularKernel_section
      (q n) (q (n + 1)) (hq (n + 1)) (i n) (r n) (hSquare n) (hKernel n) (P (n + 1)) s.val s.property
    exact ⟨⟨t, ht⟩, hComp⟩
  let s : ∀ n, Sections n := Nat.rec (Classical.choice hInitial) fun n t => (hNext n t).choose
  have hs (n : ℕ) :
      (s (n + 1)).val.comp (i n : H n →ₐ[k] H (n + 1)) =
        (r n : Q n →ₐ[k] Q (n + 1)).comp (s n).val :=
    (hNext n (s n)).choose_spec
  let e (n : ℕ) := hopfKernelProductOfSection (q n) (hFlat n) (s n).val (s n).property
  refine ⟨e, fun n x => hopfKernelProductOfSection_quotient (q n) (hFlat n) (s n).val (s n).property x,
    fun n => ?_⟩
  exact hopfKernelProductOfSection_natural (q n) (q (n + 1)) (i n) (r n) (hSquare n)
    (hFlat n) (hFlat (n + 1)) (s n).val (s n).property (s (n + 1)).val (s (n + 1)).property (hs n)

end

end EValuesFactorization
