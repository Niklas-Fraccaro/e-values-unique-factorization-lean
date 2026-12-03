import EValuesFactorization.OppositeBlockConjugation

/-! A constant Cartan flip interchanges the literal strict block subgroups over coefficient fields. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k J H ι : Type*} [Field k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

/-- The ground-field Cartan flip conjugates every opposite strict block
point over the coefficient field into the literal strict block quotient. -/
theorem exists_blockUnitriangularLift_of_cartanFlip_over_extension
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (n : H →ₐ[k] k) (p : H →ₐ[k] J)
    (hn : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n)
    (hp : BlockUnitriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) (U.val.map p)) :
    letI : Group (H →ₐ[k] J) := hopfPointGroup
    let n' := (Algebra.ofId k J).comp n
    ∃ q : (H ⧸ blockUnitriangularIdeal w U.val) →ₐ[k] J,
      q.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)) = n'⁻¹ * p * n' := by
  letI : Group (H →ₐ[k] J) := hopfPointGroup
  let n' := (Algebra.ofId k J).comp n
  let ρ := hopfPointMatrix (A := J) U hΔ hε
  let W := ρ n'
  let f : Matrix ι ι k →+* Matrix ι ι J := (algebraMap k J).mapMatrix
  have hD : f (Matrix.diagonal (fun i => (w i : k))) = Matrix.diagonal (fun i => (w i : J)) := by
    ext i j
    by_cases hij : i = j <;> simp [f, hij]
  have hWval : f (U.val.map n) = W.val := rfl
  have hW : W.val * Matrix.diagonal (fun i => (w i : J)) =
      -Matrix.diagonal (fun i => (w i : J)) * W.val := by
    simpa only [map_mul, map_neg, hD, hWval] using congrArg f hn
  have hPoint : U.val.map (n'⁻¹ * p * n') = W.inv * U.val.map p * W.val := by
    change (ρ (n'⁻¹ * p * n')).val = _
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    rfl
  have hStrict : BlockUnitriangular w (U.val.map (n'⁻¹ * p * n')) :=
    hPoint.symm ▸ blockUnitriangular_opposite_conjugate_of_cartanFlip w W (U.val.map p) hW hp
  let q := blockUnitriangularPointLift w U.val (n'⁻¹ * p * n') hStrict
  exact ⟨q, AlgHom.ext (blockUnitriangularPointLift_mk w U.val _ hStrict)⟩

end

end EValuesFactorization
