import EValuesFactorization.ActualBorelCellPrime
import EValuesFactorization.ActualBruhatDecomposition
import EValuesFactorization.ActualSimpleCellBoundary
import EValuesFactorization.OppositeBruhatCells

/-! The simple-cell prime ideals detect the literal reductive big-cell boundary. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct
universe u

variable {k H Q : Type u} {ι η σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype σ] [Fintype τ]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2700000 in
/-- The prime ideals of the literal simple opposite cells jointly test
vanishing on the leading-minor boundary. -/
theorem exists_actualSimpleBoundaryPrimes_of_rootFamilies
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hTorus : ∀ i j, i ≠ j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (R : ∀ i : b.support, ActualBruhatRootFamily c U hΔ hε hGen S.incl i.val) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
    let d := blockLeadingDetProduct w U.val
    ∃ P : b.support → Ideal H,
      (∀ i, (P i).IsPrime ∧ ∀ x : H, x ∈ P i ↔ ∀ l ∈ B', ∀ r ∈ B, (l * n i * r) x = 0) ∧
      ∀ a : H, (∀ i, a ∈ P i) → ∀ p : G, p d = 0 → p a = 0 := by
  letI : Group G := hopfPointGroup
  let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
  have hn (i : b.support) (z : C) :
      hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (S.incl z) =
        S.incl ((LieAlgebra.IsKilling.rootSystem C).coreflection i.val z : C) :=
    (R i).coreflection z
  have hUpper := actualBruhatDoubleCoset_of_rootFamilies c U hΔ hε hGen S C b w hDiag hCartanDiagonal
    hCompl π hπ hTorus xL xR hxL hxR hSpan R
  have hOpp := exists_oppositeBruhatCell_of_upperCoverage c U hΔ hε hGen S.incl b w hDiag n hn hUpper
  have hDetect := vanishing_on_actual_boundary_of_simple_cells c U hΔ hε hGen S.incl b w hDiag R hOpp
  have hBlock (i j : ι) (hij : w i ≠ w j) : π (U.val i j) = 0 :=
    hTorus i j fun h => hij (congrArg w h)
  choose P hP hVan using fun i : b.support =>
    exists_prime_vanishingIdeal_of_actualOppositeCell w U hΔ hε hGen π hπ hBlock xL xR hxL hxR hSpan (n i)
  exact ⟨P, fun i => ⟨hP i, hVan i⟩, fun a ha =>
    hDetect a (fun i => (hVan i a).mp (ha i))⟩

end

end EValuesFactorization
