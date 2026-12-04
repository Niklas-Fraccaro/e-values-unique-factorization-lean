import EValuesFactorization.MarkedSemisimpleStageData
import EValuesFactorization.ReductiveUnipotentTensor

/-! Polynomial coordinates attached to the same marked semisimple fibers
used by the universal-cover tower. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k C : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [IsDomain C]
  {H T : ℕ → Type u} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, Algebra.FiniteType k (H n)]
  [∀ n, CommRing (T n)] [∀ n, HopfAlgebra k (T n)]
  {b : ∀ n, T n →ₐc[k] H n} {Marked : ∀ n m, n ≤ m → (H n →ₐc[k] H m) → Prop}

local notation "K" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 2600000 in
/-- The unitriangular kernels of the marked projections supply the polynomial
factor over the actual semisimple coordinate union. -/
theorem exists_polynomialTensor_of_markedSemisimpleStages
    (X : ∀ n, MarkedSemisimpleStageData b Marked n) (n₀ : ℕ) :
    letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
    letI : ∀ n, HopfAlgebra k (X n).semisimple := fun n => (X n).semisimpleHopf
    ∀ (e : ∀ n, K n →ₐc[k] C) (i : ∀ n, K n →ₐc[k] K (n + 1))
      (a : ∀ n, (X n).semisimple →ₐc[k] (X (n + 1)).semisimple),
      (∀ n, Injective (e n)) → (∀ x : C, ∃ n y, e n y = x) →
      (∀ n, (e (n + 1)).comp (i n) = e n) →
      (∀ n, ∃ hs : (i n).comp (X n).projection = (X (n + 1)).projection.comp (a n),
        letI := (hopfKernelIdeal_isHopf (X n).projection).quotientHopf
        letI := (hopfKernelIdeal_isHopf (X (n + 1)).projection).quotientHopf
        Injective (hopfKernelMap (X n).projection (X (n + 1)).projection (i n) (a n) hs)) →
      let R := ⨆ n, ((e n).comp (X n).projection : (X n).semisimple →ₐ[k] C).range
      ∃ (d : ℕ) (J : Type u) (E : (R ⊗[k] MvPolynomial (Fin d ⊕ J) k) ≃ₐ[k] C),
        (∀ x : R, E (x ⊗ₜ[k] (1 : MvPolynomial (Fin d ⊕ J) k)) = (x : C)) ∧
        (∀ x : Fin d, E ((1 : R) ⊗ₜ[k] MvPolynomial.X (.inl x)) ∈ (e n₀ : K n₀ →ₐ[k] C).range) ∧
        (Surjective (algebraMap k (X n₀).semisimple) → (e n₀ : K n₀ →ₐ[k] C).range =
          Algebra.adjoin k (Set.range fun x : Fin d => E ((1 : R) ⊗ₜ[k] MvPolynomial.X (.inl x)))) := by
  letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  let S := fun n => (X n).semisimple
  letI : ∀ n, HopfAlgebra k (S n) := fun n => (X n).semisimpleHopf
  letI : ∀ n, IsDomain (S n) := fun n => (X n).semisimpleDomain
  letI : ∀ n, Algebra.FiniteType k (S n) := fun n => (X n).semisimpleFiniteType
  let g := fun n => (X n).projection
  let U := fun n => K n ⧸ hopfKernelIdeal (g n)
  letI : ∀ n, HopfAlgebra k (U n) := fun n => (hopfKernelIdeal_isHopf (g n)).quotientHopf
  intro e i a he hAll hComp hKernel
  letI (n : ℕ) : IsDomain (K n) :=
    Function.Injective.isDomain (e n : K n →ₐ[k] C) (he n)
  letI (n : ℕ) : Algebra.FiniteType k (K n) :=
    Algebra.FiniteType.of_surjective (inferInstance : Algebra.FiniteType k (H n))
      (Ideal.Quotient.mkₐ k (hopfKernelIdeal (b n)))
      (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal (b n)))
  choose hs hInj using hKernel
  have hUnitriangular (n : ℕ) : ∃ d : ℕ, Nonempty (UnitriangularHopfPresentation k (U n) d) :=
    (X n).unitriangular
  choose d hP using hUnitriangular
  let P (n : ℕ) := (hP n).some
  let j (n : ℕ) := hopfKernelMap (g n) (g (n + 1)) (i n) (a n) (hs n)
  obtain ⟨E, hE, hStep⟩ := exists_compatible_unitriangularKernel_products S K g
    (fun n => (X n).projectionInjective) i a hs d P hInj
  exact UnitriangularKernelQuotient.exists_polynomialTensor_of_compatibleProductTower S U
    (fun n => (i n : K n →ₐ[k] K (n + 1))) (fun n => (e n : K n →ₐ[k] C)) he hAll
    (fun n => congrArg (fun f : K n →ₐc[k] C => (f : K n →ₐ[k] C)) (hComp n))
    (fun n => (g n : S n →ₐ[k] K n)) (fun n => (X n).projectionInjective)
    (fun n => (a n : S n →ₐ[k] S (n + 1)))
    (fun n => congrArg (fun f : S n →ₐc[k] K (n + 1) => (f : S n →ₐ[k] K (n + 1))) (hs n))
    j d P E hE hStep n₀

end

end EValuesFactorization
