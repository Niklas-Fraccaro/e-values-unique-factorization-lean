import EValuesFactorization.CofinalHopfCovers
import EValuesFactorization.UnitriangularTorsorFactorial

/-! Factorial reductive stages and integral kernel transitions give factoriality of the cofinal cover union. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct
universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k C K : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [IsDomain C] [HopfAlgebra k C] [Field K] [Algebra k K]

/-- In a realized cofinal cover tower, it suffices to establish factoriality
of each covered reductive quotient. The unitriangular torsor product
preserves factoriality at each stage, and integral transition kernels
preserve primes in the union. -/
theorem uniqueFactorizationMonoid_tensor_of_cofinalUnitriangularCovers
    (A P B N : ℕ → Type u)
    [∀ n, CommRing (A n)] [∀ n, HopfAlgebra k (A n)]
    [∀ n, CommRing (P n)] [∀ n, HopfAlgebra k (P n)]
    [∀ n, IsDomain (P n)] [∀ n, Algebra.FiniteType k (P n)]
    [∀ n, CommRing (B n)] [∀ n, Algebra k (B n)] [∀ n, IsDomain (B n)]
    [∀ n, Algebra (B n) (P n)] [∀ n, IsScalarTower k (B n) (P n)]
    [∀ n, CommRing (N n)] [∀ n, HopfAlgebra k (N n)]
    (a : ∀ {i j : ℕ}, i ≤ j → A i →ₐc[k] A j)
    (p : ∀ {i j : ℕ}, i ≤ j → P i →ₐc[k] P j)
    (π : ∀ n, A n →ₐc[k] P n) [∀ n, Module.Finite k (P n ⧸ hopfKernelIdeal (π n))]
    (j : ∀ n, A n →ₐc[k] C)
    (hSquare : ∀ {i j : ℕ} (h : i ≤ j), (p h).comp (π i) = (π j).comp (a h))
    (hj : ∀ {n m : ℕ} (h : n ≤ m), (j m).comp (a h) = j n)
    (hCover : ∀ x : C, ∃ n y, j n y = x)
    (hLift : ∀ n, ∃ (m : ℕ) (h : n ≤ m) (l : P n →ₐc[k] A m),
      Injective ((j m).comp l) ∧ l.comp (π n) = a h)
    (hKernel : ∀ {n m : ℕ} (h : n ≤ m), IsDomain (P m ⧸ hopfKernelIdeal (p h)))
    (T : ∀ n, AffineHopfTorsor k (B n) (P n) (N n))
    (r : ℕ → ℕ) (U : ∀ n, UnitriangularHopfPresentation k (N n) (r n))
    (hRedFactorial : ∀ n, UniqueFactorizationMonoid (K ⊗[k] B n)) :
    UniqueFactorizationMonoid (K ⊗[k] C) :=
  uniqueFactorizationMonoid_tensor_of_cofinalHopfCovers A P @a @p π j @hSquare @hj hCover hLift @hKernel
    (fun n => uniqueFactorizationMonoid_tensor_of_unitriangularTorsor (T n) (U n) (hRedFactorial n))

end

end EValuesFactorization
