import EValuesFactorization.BlockUnitriangularSubgroup
import WideE.GaloisKernelReduction

/-! Opposite Borel translations preserve the Gauss factors and multiply the torus factor. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H Q ι β : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing Q] [HopfAlgebra k Q] [Fintype ι] [DecidableEq ι] [LinearOrder β]

local notation "G" => (H →ₐ[k] k)

omit [CommRing H] [HopfAlgebra k H] [CommRing Q] [HopfAlgebra k Q] in
/-- Diagonal matrix conjugation preserves the strict block subgroup. -/
theorem blockUnitriangular_conjugate_of_diagonal {w : ι → β}
    {R : Type*} [CommRing R] (D : (Matrix ι ι R)ˣ) (a b : ι → R)
    (ha : D.val = Matrix.diagonal a) (hb : D.inv = Matrix.diagonal b)
    (U : Matrix ι ι R) (hU : BlockUnitriangular w U) :
    BlockUnitriangular w (D.val * U * D.inv) := by
  have hab (i : ι) : a i * b i = 1 := by
    have h := D.val_inv
    rw [ha, hb, Matrix.diagonal_mul_diagonal] at h
    have he := congrArg (fun M : Matrix ι ι R => M i i) h
    change (Matrix.diagonal (a * b)) i i = (1 : Matrix ι ι R) i i at he
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at he
    exact he
  apply (blockUnitriangular_iff_eq_one_on_nonstrict w _).mpr
  intro i j hij
  rw [ha, hb, Matrix.mul_diagonal, Matrix.diagonal_mul,
    (blockUnitriangular_iff_eq_one_on_nonstrict w _).mp hU i j hij]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq, mul_one, hab]
  · rw [Matrix.one_apply_ne h, mul_zero, zero_mul]

set_option maxHeartbeats 1400000 in
/-- In the actual affine group, the left and right Cartan parts of two
opposite Borel translates multiply the middle Gauss factor. The other
factors stay in their respective strict closed subgroups. -/
theorem exists_gaussFactorization_of_borelTranslations
    (w : ι → β) (M : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
    (π : H →ₐc[k] Q) (hπ : ∀ i j, i ≠ j → π (M.val i j) = 0)
    (t₁ t t₂ : Q →ₐ[k] k) (l₀ l r r₀ : G)
    (hl₀ : BlockUnitriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ) (M.val.map l₀))
    (hl : BlockUnitriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ) (M.val.map l))
    (hr : BlockUnitriangular w (M.val.map r)) (hr₀ : BlockUnitriangular w (M.val.map r₀)) :
    letI : Group G := hopfPointGroup
    letI : Group (Q →ₐ[k] k) := hopfPointGroup
    let j := hopfPointPrecompose (A := k) π
    ∃ (l' r' : G),
      BlockUnitriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ) (M.val.map l') ∧
      BlockUnitriangular w (M.val.map r') ∧
      (j t₁ * l₀) * (l * j t * r) * (j t₂ * r₀) = l' * j (t₁ * t * t₂) * r' := by
  letI : Group G := hopfPointGroup
  letI : Group (Q →ₐ[k] k) := hopfPointGroup
  let j := hopfPointPrecompose (A := k) π
  let ρ := hopfPointMatrix (A := k) M hΔ hε
  have hMul (p q : G) : M.val.map (p * q) = M.val.map p * M.val.map q :=
    congrArg Units.val (map_mul ρ p q)
  have hDiag (q : Q →ₐ[k] k) : (ρ (j q)).val = Matrix.diagonal (fun i => q (π (M.val i i))) := by
    ext i h
    change q (π (M.val i h)) = Matrix.diagonal (fun i => q (π (M.val i i))) i h
    by_cases hi : i = h
    · subst h
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hi, hπ i h hi, map_zero]
  have hConj {β' : Type _} [LinearOrder β'] {w' : ι → β'} (q : Q →ₐ[k] k) (p : G)
      (hp : BlockUnitriangular w' (M.val.map p)) :
      BlockUnitriangular w' (M.val.map (j q * p * (j q)⁻¹)) := by
    rw [hMul (j q * p) _, hMul (j q) p]
    have hInv : M.val.map ((j q)⁻¹ : G) = (ρ (j q)).inv := congrArg Units.val (map_inv ρ (j q))
    rw [hInv]
    refine blockUnitriangular_conjugate_of_diagonal (ρ (j q))
      (fun i => q (π (M.val i i))) (fun i => (q⁻¹ : Q →ₐ[k] k) (π (M.val i i))) (hDiag q) ?_ _ hp
    rw [← hInv, ← map_inv j]
    exact hDiag q⁻¹
  let l' := j t₁ * (l₀ * l) * (j t₁)⁻¹
  let r' := (j t₂)⁻¹ * r * j t₂ * r₀
  refine ⟨l', r', ?_, ?_, ?_⟩
  · apply hConj
    rw [hMul]
    exact hl₀.mul hl
  · change BlockUnitriangular w (M.val.map ((j t₂)⁻¹ * r * j t₂ * r₀))
    rw [hMul ((j t₂)⁻¹ * r * j t₂) r₀]
    have h := hConj t₂⁻¹ r hr
    rw [map_inv, inv_inv] at h
    exact h.mul hr₀
  · change (j t₁ * l₀) * (l * j t * r) * (j t₂ * r₀) = l' * j (t₁ * t * t₂) * r'
    rw [map_mul j (t₁ * t) t₂, map_mul j t₁ t]
    dsimp only [l', r']
    group

end

end EValuesFactorization
