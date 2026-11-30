import EValuesFactorization.RamifiedStageDerivation

/-! A refinement of the right scalar factor is ordinary algebra base change. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {R B C S : Type*} [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R S] [Algebra B C] [IsScalarTower R B C]

attribute [local instance] Algebra.TensorProduct.rightAlgebra Algebra.TensorProduct.right_isScalarTower

private def rightTensorSwap (R B S : Type*) [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] : S ⊗[R] B ≃ₐ[B] B ⊗[R] S :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R S B).toRingEquiv) (fun _ => rfl)

/-- When the base acts on the right factor, scalar extension replaces just that factor. -/
def relativeTensorBaseChangeEquiv : C ⊗[B] (S ⊗[R] B) ≃ₐ[C] S ⊗[R] C :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) (rightTensorSwap R B S)).trans
    ((Algebra.TensorProduct.cancelBaseChange R B C C S).trans (rightTensorSwap R C S).symm)

@[simp] theorem relativeTensorBaseChangeEquiv_tmul (c : C) (s : S) (b : B) :
    relativeTensorBaseChangeEquiv (c ⊗ₜ[B] (s ⊗ₜ[R] b)) =
      s ⊗ₜ[R] (algebraMap B C b * c) := by
  rw [← Algebra.smul_def]
  rfl

@[simp] theorem relativeTensorBaseChangeEquiv_symm_tmul (s : S) (c : C) :
    (relativeTensorBaseChangeEquiv (R := R) (B := B) (C := C) (S := S)).symm (s ⊗ₜ[R] c) =
      c ⊗ₜ[B] (s ⊗ₜ[R] (1 : B)) := by
  apply (relativeTensorBaseChangeEquiv (R := R) (B := B) (C := C) (S := S)).injective
  rw [AlgEquiv.apply_symm_apply, relativeTensorBaseChangeEquiv_tmul, map_one, one_mul]

section Differential

variable {k : Type*} [CommRing k] [Algebra k R] [Algebra k B] [Algebra k C] [Algebra k S]
  [IsScalarTower k R B] [IsScalarTower k R C] [IsScalarTower k R S] [IsScalarTower k B C]
  (dR : Derivation k R R) (dB : Derivation k B B) (dC : Derivation k C C) (dS : Derivation k S S)
  (hB : ∀ a, dB (algebraMap R B a) = algebraMap R B (dR a))
  (hC : ∀ a, dC (algebraMap R C a) = algebraMap R C (dR a))
  (hS : ∀ a, dS (algebraMap R S a) = algebraMap R S (dR a))
  (hBC : ∀ b, dC (algebraMap B C b) = algebraMap B C (dB b))

local instance relativeTensorRightScalarTower : IsScalarTower k B (S ⊗[R] B) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    calc
      algebraMap k (S ⊗[R] B) a = algebraMap R (S ⊗[R] B) (algebraMap k R a) :=
        IsScalarTower.algebraMap_apply k R (S ⊗[R] B) a
      _ = algebraMap B (S ⊗[R] B) (algebraMap R B (algebraMap k R a)) :=
        IsScalarTower.algebraMap_apply R B (S ⊗[R] B) (algebraMap k R a)
      _ = algebraMap B (S ⊗[R] B) (algebraMap k B a) :=
        congrArg (algebraMap B (S ⊗[R] B)) (IsScalarTower.algebraMap_apply k R B a).symm

/-- The derivation on the relative tensor product extends that of its right factor. -/
theorem mixedRelativeTensorDerivation_right_algebraMap (b : B) :
    StrictEUnit.mixedRelativeTensorDerivation dR dS dB hS hB (algebraMap B (S ⊗[R] B) b) =
      algebraMap B (S ⊗[R] B) (dB b) := by
  change dS (1 : S) ⊗ₜ[R] b + (1 : S) ⊗ₜ[R] dB b = (1 : S) ⊗ₜ[R] dB b
  rw [dS.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]

set_option synthInstance.maxHeartbeats 120000 in
/-- The base-change equivalence commutes with the relative Leibniz derivations. -/
theorem relativeTensorBaseChangeEquiv_differential (x : C ⊗[B] (S ⊗[R] B)) :
    let dSB := StrictEUnit.mixedRelativeTensorDerivation dR dS dB hS hB
    let dSC := StrictEUnit.mixedRelativeTensorDerivation dR dS dC hS hC
    let hSB := mixedRelativeTensorDerivation_right_algebraMap dR dB dS hB hS
    let e := relativeTensorBaseChangeEquiv (R := R) (B := B) (C := C) (S := S)
    dSC (e x) = e (StrictEUnit.mixedRelativeTensorDerivation dB dC dSB hBC hSB x) := by
  let dSB := StrictEUnit.mixedRelativeTensorDerivation dR dS dB hS hB
  let dSC := StrictEUnit.mixedRelativeTensorDerivation dR dS dC hS hC
  let hSB := mixedRelativeTensorDerivation_right_algebraMap dR dB dS hB hS
  let e := relativeTensorBaseChangeEquiv (R := R) (B := B) (C := C) (S := S)
  refine mixedRelativeTensorDerivation_map_out dB dC dSB dSC hBC hSB e.toRingHom ?_ ?_ x
  · intro c
    change dSC (e (c ⊗ₜ[B] ((1 : S) ⊗ₜ[R] (1 : B)))) =
      e (dC c ⊗ₜ[B] ((1 : S) ⊗ₜ[R] (1 : B)))
    simp only [dSC, e, relativeTensorBaseChangeEquiv_tmul, map_one, one_mul,
      StrictEUnit.mixedRelativeTensorDerivation_tmul, dS.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  · intro y
    change dSC (e ((1 : C) ⊗ₜ[B] y)) = e ((1 : C) ⊗ₜ[B] dSB y)
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul s b =>
      simp only [dSC, dSB, e, relativeTensorBaseChangeEquiv_tmul, mul_one,
        StrictEUnit.mixedRelativeTensorDerivation_tmul, TensorProduct.tmul_add, map_add, hBC]

end Differential

end

end EValuesFactorization
