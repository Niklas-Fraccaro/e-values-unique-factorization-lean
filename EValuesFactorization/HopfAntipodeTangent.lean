import EValuesFactorization.HopfInvariantDifferentialTransport
import WideE.HopfPointGroup

/-! The derivative of inversion at any scalar identity of an affine Hopf
group is negation. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Invariant derivation followed by the counit sends the antipode to
the negative of the original tangent coefficient. -/
theorem counit_invariantDerivation_antipode
    (D : hopfInvariantDerivations k H) (a : H) :
    Bialgebra.counitAlgHom k H (D.val (hopfAntipodeAlgHom k H a)) =
      -Bialgebra.counitAlgHom k H (D.val a) := by
  let ε := Bialgebra.counitAlgHom k H
  let S := hopfAntipodeAlgHom k H
  let d : H →ₗ[k] k := ε.toLinearMap.comp D.val.toLinearMap
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  have hε (x : H) : ε (S x) = ε x :=
    AlgHom.congr_fun (show ε.comp S = ε from inv_one) x
  have hd (x y : H) : d (x * y) = ε x * d y + d x * ε y := by
    change ε (D.val (x * y)) = ε x * ε (D.val y) + ε (D.val x) * ε y
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, mul_comm (ε y)]
  have hConst (x : k) : d (algebraMap k H x) = 0 := by
    change ε (D.val (algebraMap k H x)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  have h (z : H ⊗[k] H) :
      d (LinearMap.mul' k H (S.toLinearMap.rTensor H z)) =
        d (TensorProduct.lid k H (ε.toLinearMap.rTensor H z)) +
          d (S (TensorProduct.rid k H (ε.toLinearMap.lTensor H z))) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_add]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
        hd, hε, map_smul, smul_eq_mul]
      rw [mul_comm (d (S x))]
  have hΔ := h (Coalgebra.comul (R := k) a)
  rw [show S.toLinearMap = HopfAlgebra.antipode (R := k) (A := H) from hopfAntipodeAlgHom_toLinearMap] at hΔ
  change d (LinearMap.mul' k H ((HopfAlgebra.antipode (R := k) (A := H)).rTensor H
      (Coalgebra.comul (R := k) a))) =
    d (TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (Coalgebra.comul (R := k) a))) +
      d (S (TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H
        (Coalgebra.comul (R := k) a)))) at hΔ
  rw [HopfAlgebra.mul_antipode_rTensor_comul_apply, hConst, Coalgebra.rTensor_counit_comul,
    Coalgebra.lTensor_counit_comul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at hΔ
  exact eq_neg_of_add_eq_zero_right hΔ.symm

end EValuesFactorization
