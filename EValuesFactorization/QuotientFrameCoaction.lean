import EValuesFactorization.InjectiveTorsorCoaction
import EValuesFactorization.QuotientFrameBaseChange

/-! Restriction of the original coaction to the quotient frame algebra. -/

open scoped TensorProduct Matrix

namespace EValuesFactorization

open WideE

section Frame

variable {B P ι : Type*} [CommRing B] [CommRing P] [Algebra B P]
  [Fintype ι] [DecidableEq ι]

/-- The original frame as a matrix unit over its generated algebra. -/
def coverFrameSubalgebraUnit (Y : (Matrix ι ι P)ˣ) :
    (Matrix ι ι (coverFrameSubalgebra B Y))ˣ := by
  let R := coverFrameSubalgebra B Y
  let A : Matrix ι ι R := fun i j => ⟨Y.val i j, coverFrameSubalgebra_entry Y i j⟩
  let I : Matrix ι ι R := fun i j => ⟨(Y⁻¹).val i j, coverFrameSubalgebra_invEntry Y i j⟩
  let f : Matrix ι ι R →+* Matrix ι ι P := R.val.toRingHom.mapMatrix
  have hf : Function.Injective f := Matrix.map_injective Subtype.val_injective
  refine ⟨A, I, hf ?_, hf ?_⟩
  · rw [map_mul f, map_one f]
    exact Y.val_inv
  · rw [map_mul f, map_one f]
    exact Y.inv_val

@[simp] theorem coverFrameSubalgebraUnit_val (Y : (Matrix ι ι P)ˣ) (a b : ι) :
    ((coverFrameSubalgebraUnit (B := B) Y).val a b : P) = Y.val a b := rfl

@[simp] theorem coverFrameSubalgebraUnit_inv_val (Y : (Matrix ι ι P)ˣ) (a b : ι) :
    (((coverFrameSubalgebraUnit (B := B) Y)⁻¹).val a b : P) = (Y⁻¹).val a b := rfl

end Frame

section Coaction

variable {k B P H J ι : Type*}
  [Field k] [CommRing B] [CommRing P] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P]
  [HopfAlgebra k H] [Algebra k J] [Fintype ι] [DecidableEq ι]

local notation "lP" => (Algebra.TensorProduct.includeLeft : P →ₐ[k] P ⊗[k] H)
local notation "rH" => (Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The coaction on the literal frame subalgebra and the original frame
equivariance both restrict along the given injective group coordinate map. -/
theorem exists_coverFrameSubalgebraCoaction (X : AffineHopfTorsor k B P H)
    (j : J →ₐ[k] H) (hj : Function.Injective j)
    (U : (Matrix ι ι J)ˣ) (Y : (Matrix ι ι P)ˣ)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (lP).toRingHom * U.val.map ((rH).comp j).toRingHom) :
    let R := coverFrameSubalgebra B Y
    let Z := coverFrameSubalgebraUnit (B := B) Y
    let L : R →ₐ[k] R ⊗[k] J := Algebra.TensorProduct.includeLeft
    let M : J →ₐ[k] R ⊗[k] J := Algebra.TensorProduct.includeRight
    ∃ ρ : R →ₐ[B] R ⊗[k] J,
      (∀ a, Algebra.TensorProduct.map R.val j (ρ a) = X.coaction (R.val a)) ∧
      Z.val.map ρ.toRingHom = Z.val.map L.toRingHom * U.val.map M.toRingHom := by
  intro R Z L M
  let f : R ⊗[k] J →ₐ[B] P ⊗[k] H := Algebra.TensorProduct.map R.val j
  have hf : Function.Injective f := tensorAlgMap_injective R.val j Subtype.val_injective hj
  have hL (a : R) : f (L a) = (lP) (R.val a) := by
    change f (a ⊗ₜ[k] (1 : J)) = R.val a ⊗ₜ[k] (1 : H)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hM (a : J) : f (M a) = ((rH).comp j) a := by
    change f ((1 : R) ⊗ₜ[k] a) = (1 : P) ⊗ₜ[k] j a
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hRange : R ≤ f.range.comap X.coaction := by
    apply Algebra.adjoin_le
    rintro a (⟨⟨i, m⟩, rfl⟩ | ⟨⟨i, m⟩, rfl⟩)
    · change (Y.val.map X.coaction.toRingHom) i m ∈ f.range
      rw [hY, Matrix.mul_apply]
      apply Subalgebra.sum_mem
      intro v _
      exact f.range.mul_mem
        ⟨L (Z.val i v), hL _⟩ ⟨M (U.val v m), hM _⟩
    · change ((Y⁻¹).val.map X.coaction.toRingHom) i m ∈ f.range
      rw [coverFrame_inverse_equivariance X j U Y hY, Matrix.mul_apply]
      apply Subalgebra.sum_mem
      intro v _
      exact f.range.mul_mem
        ⟨M ((U⁻¹).val i v), hM _⟩ ⟨L ((Z⁻¹).val v m), hL _⟩
  let g : R →ₐ[B] f.range :=
    (X.coaction.comp R.val).codRestrict f.range (fun a => hRange a.property)
  let e := AlgEquiv.ofInjective f hf
  let ρ := e.symm.toAlgHom.comp g
  have hρ (a : R) : f (ρ a) = X.coaction (R.val a) := by
    exact congrArg Subtype.val (e.apply_symm_apply (g a))
  refine ⟨ρ, hρ, ?_⟩
  let fm : Matrix ι ι (R ⊗[k] J) →+* Matrix ι ι (P ⊗[k] H) := f.toRingHom.mapMatrix
  have hfm : Function.Injective fm := Matrix.map_injective hf
  apply hfm
  rw [map_mul fm]
  have ha : fm (Z.val.map ρ.toRingHom) = Y.val.map X.coaction.toRingHom :=
    Matrix.ext fun i m => hρ (Z.val i m)
  have hb : fm (Z.val.map L.toRingHom) = Y.val.map (lP).toRingHom :=
    Matrix.ext fun i m => hL (Z.val i m)
  have hc : fm (U.val.map M.toRingHom) = U.val.map ((rH).comp j).toRingHom :=
    Matrix.ext fun i m => hM (U.val i m)
  rw [ha, hb, hc, hY]

end Coaction

end EValuesFactorization
