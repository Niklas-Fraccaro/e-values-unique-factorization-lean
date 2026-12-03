import EValuesFactorization.OppositeBlockConjugationExtension

/-! A subgroup containing a Cartan flip and one strict block factor contains the opposite factor. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H J ι : Type*} [Field k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

local notation "G" => (H →ₐ[k] J)

/-- The Cartan flip supplies the opposite block factor in the same point
subgroup, over an arbitrary coefficient field. -/
theorem subgroup_contains_oppositeBlock_of_containingCartanFlip
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (n : H →ₐ[k] k)
    (hn : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n) :
    letI : Group G := hopfPointGroup
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    ∀ S : Subgroup G, (Algebra.ofId k J).comp n ∈ S →
      (∀ l : (H ⧸ blockUnitriangularIdeal w U.val) →ₐ[k] J,
        l.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)) ∈ S) →
      ∀ r : (H ⧸ blockUnitriangularIdeal w' U.val) →ₐ[k] J,
        r.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w' U.val)) ∈ S := by
  letI : Group G := hopfPointGroup
  let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
  let n' := (Algebra.ofId k J).comp n
  change ∀ S : Subgroup G, n' ∈ S → _ →
    ∀ r : (H ⧸ blockUnitriangularIdeal w' U.val) →ₐ[k] J,
      r.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w' U.val)) ∈ S
  intro S hN hSL r
  let p := r.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w' U.val))
  have hp : BlockUnitriangular w' (U.val.map p) :=
    (blockUnitriangular_quotientMatrix (k := k) w' U).map r.toRingHom
  obtain ⟨q, hq⟩ :=
    exists_blockUnitriangularLift_of_cartanFlip_over_extension w U hΔ hε n p hn hp
  have hc : n'⁻¹ * p * n' ∈ S := hq ▸ hSL q
  have hProduct : n' * (n'⁻¹ * p * n') * n'⁻¹ ∈ S :=
    S.mul_mem (S.mul_mem hN hc) (S.inv_mem hN)
  have hEq : n' * (n'⁻¹ * p * n') * n'⁻¹ = p := by group
  change p ∈ S
  exact hEq ▸ hProduct

end

end EValuesFactorization
