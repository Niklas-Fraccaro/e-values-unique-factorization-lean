import EValuesFactorization.CentralProductCoaction
import WideE.HopfAntipode

/-! The relative group chart of a trivialized connected affine product. -/

noncomputable section

namespace EValuesFactorization

open WideE StrictEUnit
open scoped TensorProduct

variable {k B H : Type*} [CommRing k] [CommRing B] [CommRing H]
  [Algebra k B] [HopfAlgebra k H]

local notation "A" => B ⊗[k] H

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The connected right coaction determines the multiplication chart over
the Kummer coordinate algebra. -/
theorem exists_connectedProductChart :
    ∃ E : (A ⊗[B] A) ≃ₐ[A] A ⊗[k] H,
      ∀ a b : A, E (a ⊗ₜ[B] b) = (a ⊗ₜ[k] (1 : H)) * productConstantCoaction k B H b := by
  let e₀ : A ⊗[B] A ≃ₐ[A] A ⊗[k] H := Algebra.TensorProduct.cancelBaseChange k B A A H
  let e₁ := Algebra.TensorProduct.assoc k B H H
  let e₂ := Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[k] B) (hopfTranslationChart k H)
  let F : A ⊗[B] A ≃ₐ[k] A ⊗[k] H := (e₀.restrictScalars k).trans (e₁.trans (e₂.trans e₁.symm))
  have hF0 : F 0 = 0 := map_zero F.toRingHom
  have hFAdd (a b : A ⊗[B] A) : F (a + b) = F a + F b := map_add F.toRingHom a b
  have hEval (a b : A) : F (a ⊗ₜ[B] b) = (a ⊗ₜ[k] (1 : H)) * productConstantCoaction k B H b := by
    induction a using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, hF0, zero_mul]
    | add a x ha hx => simp only [TensorProduct.add_tmul, hFAdd, ha, hx, add_mul]
    | tmul s h =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, hF0, map_zero, mul_zero]
      | add b y hb hy => simp only [TensorProduct.tmul_add, hFAdd, map_add, hb, hy, mul_add]
      | tmul t j =>
        apply e₁.injective
        have hLeft : e₀ ((s ⊗ₜ[k] h) ⊗ₜ[B] (t ⊗ₜ[k] j)) = ((t * s) ⊗ₜ[k] h) ⊗ₜ[k] j := by
          change Algebra.TensorProduct.cancelBaseChange k B A A H
            ((s ⊗ₜ[k] h) ⊗ₜ[B] (t ⊗ₜ[k] j)) = _
          rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]
          change ((t ⊗ₜ[k] (1 : H)) * (s ⊗ₜ[k] h)) ⊗ₜ[k] j = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have hRight : hopfTranslationChart k H (h ⊗ₜ[k] j) =
            (h ⊗ₜ[k] (1 : H)) * Bialgebra.comulAlgHom k H j := rfl
        have hEF (z : A ⊗[B] A) : e₁ (F z) = e₂ (e₁ (e₀ z)) := e₁.apply_symm_apply _
        rw [hEF, hLeft, show e₁ (((t * s) ⊗ₜ[k] h) ⊗ₜ[k] j) =
          (t * s) ⊗ₜ[k] (h ⊗ₜ[k] j) from rfl, map_mul, productConstantCoaction_tmul]
        rw [show e₁ ((s ⊗ₜ[k] h) ⊗ₜ[k] (1 : H)) = s ⊗ₜ[k] (h ⊗ₜ[k] (1 : H)) from rfl,
          show e₁ ((Algebra.TensorProduct.assoc k B H H).symm
            (t ⊗ₜ[k] Bialgebra.comulAlgHom k H j)) = t ⊗ₜ[k] Bialgebra.comulAlgHom k H j from
            e₁.apply_symm_apply _]
        change (t * s) ⊗ₜ[k] hopfTranslationChart k H (h ⊗ₜ[k] j) =
          (s ⊗ₜ[k] (h ⊗ₜ[k] (1 : H))) * (t ⊗ₜ[k] Bialgebra.comulAlgHom k H j)
        rw [hRight, Algebra.TensorProduct.tmul_mul_tmul, mul_comm t s]
  let E : A ⊗[B] A ≃ₐ[A] A ⊗[k] H := {
    toRingEquiv := F.toRingEquiv
    commutes' := by
      intro a
      change F (a ⊗ₜ[B] (1 : A)) = a ⊗ₜ[k] (1 : H)
      rw [hEval, map_one, mul_one] }
  exact ⟨E, hEval⟩

end EValuesFactorization
