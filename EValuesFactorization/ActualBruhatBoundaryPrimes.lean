import EValuesFactorization.ActualBorelCellPrime
import EValuesFactorization.BigCellBoundaryOpen
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! The radical of the actual big-cell equation is the intersection of the boundary-cell primes. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

/-- Every minimal prime of an ideal belongs to any finite family of primes
whose intersection is its radical. -/
theorem minimalPrimes_subset_range_of_radical_eq_iInf {R I : Type*} [CommSemiring R] [Fintype I]
    (J : Ideal R) (P : I → Ideal R) (hP : ∀ i, (P i).IsPrime) (hJ : J.radical = ⨅ i, P i) :
    J.minimalPrimes ⊆ Set.range P := by
  intro Q hQ
  have hLe : J.radical ≤ Q := hQ.1.1.radical_le_iff.mpr hQ.1.2
  have hInf : (Finset.univ : Finset I).inf P ≤ Q := by
    rwa [Finset.inf_univ_eq_iInf, ← hJ]
  obtain ⟨i, _, hi⟩ := hQ.1.1.inf_le'.mp hInf
  have hBelow : J ≤ P i := by
    apply (Ideal.le_radical : J ≤ J.radical).trans
    rw [hJ]
    exact iInf_le P i
  exact ⟨i, le_antisymm hi (hQ.2 ⟨hP i, hBelow⟩ hi)⟩

universe u

variable {k H Q : Type u} {ι β σ τ J : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype σ] [Fintype τ]

local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2400000 in
/-- The boundary of the literal big cell has exactly the radical ideal
obtained by intersecting the primes of the vanishing opposite cells. -/
theorem exists_prime_family_of_actualBruhatBoundary
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hBlock : ∀ i j, w i ≠ w j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (n : J → G) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → βᵒᵈ) U hΔ hε
    let d := blockLeadingDetProduct w U.val
    (∀ p : G, ∃ i : J, ∃ l ∈ B', ∃ r ∈ B, p = l * n i * r) →
    ∃ P : {i : J // n i d = 0} → Ideal H,
      (∀ i, (P i).IsPrime ∧ ∀ x : H, x ∈ P i ↔ ∀ l ∈ B', ∀ r ∈ B, (l * n i.val * r) x = 0) ∧
      (Ideal.span ({d} : Set H)).radical = ⨅ i, P i := by
  classical
  letI : Group G := hopfPointGroup
  let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
  let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → βᵒᵈ) U hΔ hε
  let d := blockLeadingDetProduct w U.val
  let I := {i : J // n i d = 0}
  change (∀ p : G, ∃ i : J, ∃ l ∈ B', ∃ r ∈ B, p = l * n i * r) →
    ∃ P : I → Ideal H,
      (∀ i, (P i).IsPrime ∧ ∀ x : H, x ∈ P i ↔ ∀ l ∈ B', ∀ r ∈ B, (l * n i.val * r) x = 0) ∧
      (Ideal.span ({d} : Set H)).radical = ⨅ i, P i
  intro hCover
  choose P hP hVan using fun i : I =>
    exists_prime_vanishingIdeal_of_actualOppositeCell w U hΔ hε hGen π hπ hBlock xL xR hxL hxR hSpan (n i.val)
  have hZero {l : G} (hl : l ∈ B') (i : J) {r : G} (hr : r ∈ B) :
      (l * n i * r) d = 0 ↔ (n i) d = 0 := by
    simpa only [not_not] using not_congr
      (blockLeadingDetProduct_ne_zero_iff_oppositeBorel w U hΔ hε l (n i) r hl hr)
  have hd (i : I) : d ∈ P i := by
    apply (hVan i d).mpr
    intro l hl r hr
    exact (hZero hl i.val hr).mpr i.prop
  refine ⟨P, fun i => ⟨hP i, hVan i⟩, le_antisymm ?_ ?_⟩
  · apply le_iInf
    intro i
    exact (hP i).radical_le_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hd i)))
  · intro x hx
    apply mem_radical_span_of_vanishing (F := k)
    intro p hp
    obtain ⟨i, l, hl, r, hr, hEq⟩ := hCover p
    have hi : n i d = 0 := (hZero hl i hr).mp (hEq ▸ hp)
    let j : I := ⟨i, hi⟩
    have hxj : x ∈ P j := (iInf_le P j) hx
    rw [hEq]
    exact (hVan j x).mp hxj l hl r hr

end

end EValuesFactorization
