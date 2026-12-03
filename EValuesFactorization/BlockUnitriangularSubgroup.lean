import WideE.BlockExponential
import WideE.WeightCentralizer

/-! The closed subgroups of a faithful matrix group cut out by strict block conditions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

section Matrices

variable {H ι β : Type*} [CommRing H] [Fintype ι] [DecidableEq ι] [LinearOrder β]
  (w : ι → β)

omit [Fintype ι] in
theorem blockUnitriangular_iff_eq_one_on_nonstrict (M : Matrix ι ι H) :
    BlockUnitriangular w M ↔ ∀ i j, ¬w i < w j → M i j = (1 : Matrix ι ι H) i j := by
  constructor
  · intro hM i j h
    rcases (le_of_not_gt h).eq_or_lt with he | hl
    · exact hM.2 i j he.symm
    · exact (hM.1 hl).trans (Matrix.one_apply_ne (fun hn => hl.ne (congrArg w hn.symm))).symm
  · intro hM
    refine ⟨?_, fun i j h => hM i j (not_lt_of_ge h.ge)⟩
    intro i j h
    rw [hM i j (not_lt_of_gt h), Matrix.one_apply_ne]
    exact fun hn => h.ne (congrArg w hn.symm)

theorem blockUnitriangular_inv (M : (Matrix ι ι H)ˣ) (hM : BlockUnitriangular w M.val) :
    BlockUnitriangular w M.inv := by
  letI : Invertible M.val := Units.invertible M
  have hInv : M.inv.BlockTriangular w := by
    change (↑(M⁻¹) : Matrix ι ι H).BlockTriangular w
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hM.1
  refine ⟨hInv, fun i j hij => ?_⟩
  calc
    M.inv i j = (M.inv * (1 : Matrix ι ι H)) i j := by rw [mul_one]
    _ = (M.inv * M.val) i j := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      rcases lt_trichotomy (w l) (w j) with hl | he | hl
      · rw [hInv (hl.trans_eq hij.symm), zero_mul, zero_mul]
      · rw [hM.2 l j he]
      · simp only [hM.1 hl, Matrix.one_apply_ne (fun hn => hl.ne (congrArg w hn.symm)), mul_zero]
    _ = (1 : Matrix ι ι H) i j := by rw [M.inv_val]

end Matrices

section Subgroup

variable {k H ι β : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Fintype ι]
  [DecidableEq ι] [LinearOrder β] (w : ι → β)

/-- Equations cutting out the intersection with the strictly block upper unitriangular group. -/
def blockUnitriangularIdeal (M : Matrix ι ι H) : Ideal H :=
  Ideal.span {a | ∃ i j, ¬w i < w j ∧ M i j - (1 : Matrix ι ι H) i j = a}

variable (U : (Matrix ι ι H)ˣ)

local notation "I" => blockUnitriangularIdeal w U.val
local notation "Q" => H ⧸ I
local notation "π" => Ideal.Quotient.mkₐ k I

/-- The universal point of the quotient satisfies the defining block equations. -/
theorem blockUnitriangular_quotientMatrix :
    BlockUnitriangular w (U.val.map π) := by
  apply (blockUnitriangular_iff_eq_one_on_nonstrict w _).mpr
  intro i j hij
  have h : π (U.val i j - (1 : Matrix ι ι H) i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, j, hij, rfl⟩)
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).trans (congrArg (fun M : Matrix ι ι Q => M i j) (map_one (π).toRingHom.mapMatrix))

/-- The equations of the strict block unitriangular subgroup form a Hopf ideal. -/
theorem blockUnitriangularIdeal_isHopf
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0) :
    IsHopfIdeal k I := by
  classical
  have hV := blockUnitriangular_quotientMatrix (k := k) w U
  refine IsHopfIdeal.span_of_generators k _ ?_ ?_ ?_
  · rintro _ ⟨i, j, hij, rfl⟩
    let L : Q →ₐ[k] Q ⊗[k] Q := Algebra.TensorProduct.includeLeft
    let R : Q →ₐ[k] Q ⊗[k] Q := Algebra.TensorProduct.includeRight
    let φ := (Algebra.TensorProduct.map π π).comp (Bialgebra.comulAlgHom k H)
    change φ (U.val i j - (1 : Matrix ι ι H) i j) = 0
    rw [map_sub, sub_eq_zero]
    have hProd : ((U.val.map π).map L * (U.val.map π).map R) i j =
        (1 : Matrix ι ι (Q ⊗[k] Q)) i j :=
      (blockUnitriangular_iff_eq_one_on_nonstrict w _).mp
        ((hV.map L.toRingHom).mul (hV.map R.toRingHom)) i j hij
    calc
      φ (U.val i j) = ((U.val.map π).map L * (U.val.map π).map R) i j := by
        change Algebra.TensorProduct.map π π (Coalgebra.comul (R := k) (U.val i j)) = _
        rw [hΔ i j, map_sum, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro l _
        rw [Algebra.TensorProduct.map_tmul]
        change _ = (π (U.val i l) ⊗ₜ[k] (1 : Q)) * ((1 : Q) ⊗ₜ[k] π (U.val l j))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = _ := hProd.trans
        (congrArg (fun M : Matrix ι ι (Q ⊗[k] Q) => M i j) (map_one φ.toRingHom.mapMatrix)).symm
  · rintro _ ⟨i, j, _, rfl⟩
    change (Bialgebra.counitAlgHom k H) (U.val i j - (1 : Matrix ι ι H) i j) = 0
    rw [map_sub, sub_eq_zero, Bialgebra.counitAlgHom_apply, hε, Matrix.one_apply]
    split_ifs <;> simp
  · rintro _ ⟨i, j, hij, rfl⟩
    let V : (Matrix ι ι Q)ˣ := U.map (π).toRingHom.mapMatrix.toMonoidHom
    let σ := HopfAlgebra.antipode (R := k) (A := H)
    change π (σ (U.val i j - (1 : Matrix ι ι H) i j)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    have hInv : V.inv i j = (1 : Matrix ι ι Q) i j :=
      (blockUnitriangular_iff_eq_one_on_nonstrict w _).mp
        (blockUnitriangular_inv w V hV) i j hij
    have hEq : V.inv i j = π (σ (U.val i j)) :=
      congrArg (fun M : Matrix ι ι H => π (M i j)) (hopfMatrix_inv_eq_map_antipode U hΔ hε)
    rw [← hEq, hInv, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [σ, HopfAlgebra.antipode_one]

end Subgroup

section Points

variable {k H A ι β : Type*} [CommRing k] [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] (w : ι → β) (M : Matrix ι ι H)

/-- Every point satisfying the strict block equations factors through the actual closed subgroup. -/
def blockUnitriangularPointLift (p : H →ₐ[k] A) (hp : BlockUnitriangular w (M.map p)) :
    (H ⧸ blockUnitriangularIdeal w M) →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ p (by
    change blockUnitriangularIdeal w M ≤ RingHom.ker p.toRingHom
    unfold blockUnitriangularIdeal
    rw [Ideal.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    change p (M i j - (1 : Matrix ι ι H) i j) = 0
    rw [map_sub, sub_eq_zero]
    exact ((blockUnitriangular_iff_eq_one_on_nonstrict w _).mp hp i j hij).trans
      (congrArg (fun N : Matrix ι ι A => N i j) (map_one p.toRingHom.mapMatrix)).symm)

@[simp]
theorem blockUnitriangularPointLift_mk (p : H →ₐ[k] A) (hp : BlockUnitriangular w (M.map p)) (a : H) :
    blockUnitriangularPointLift w M p hp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w M) a) = p a :=
  rfl

end Points

end

end EValuesFactorization
