import EValuesFactorization.GeometricIntegrality
import WideE.HopfPointGroup
import WideE.HopfSmoothLocus

/-! Two points of a nonempty principal open suffice to represent any group point. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

variable {k H : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

private theorem hopfPointMul_translate_eval (p q : H →ₐ[k] k) (a : H) :
    hopfPointMul p q a = q (hopfTranslation p a) := by
  change tensorPoint p q (Bialgebra.comulAlgHom k H a) =
    q ((Algebra.TensorProduct.lid k H) (Algebra.TensorProduct.map p (AlgHom.id k H)
      (Bialgebra.comulAlgHom k H a)))
  generalize Bialgebra.comulAlgHom k H a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul b c =>
    simp only [tensorPoint_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lid_tmul, map_smul, smul_eq_mul]

/-- Every point of an integral affine group is a quotient of two points
of its nonempty principal open. -/
theorem exists_mul_inv_of_principalOpen {a : H} (ha : a ≠ 0) (g : H →ₐ[k] k) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    ∃ p q : H →ₐ[k] k, p a ≠ 0 ∧ q a ≠ 0 ∧ g = p * q⁻¹ := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  have hg : hopfTranslation g⁻¹ a ≠ 0 := fun h =>
    ha ((hopfTranslation g⁻¹).injective (h.trans (map_zero _).symm))
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (mul_ne_zero ha hg)
  rw [map_mul] at hp
  let q := g⁻¹ * p
  refine ⟨p, q, (mul_ne_zero_iff.mp hp).1, ?_, ?_⟩
  · change hopfPointMul g⁻¹ p a ≠ 0
    rw [hopfPointMul_translate_eval]
    exact (mul_ne_zero_iff.mp hp).2
  · simp [q, mul_assoc]


end

end EValuesFactorization
