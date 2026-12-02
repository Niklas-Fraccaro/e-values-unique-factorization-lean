import WideE.HopfPointGroup

/-! Hopf operations that restrict to an exhaustive family of stages satisfy
the Hopf algebra laws on the full algebra. -/

namespace EValuesFactorization

noncomputable section

open Function StrictEUnit
open scoped TensorProduct

variable {k A I : Type*} [CommRing k] [CommRing A] [Algebra k A]
  {H : I → Type*} [∀ i, CommRing (H i)] [∀ i, HopfAlgebra k (H i)]
  (j : ∀ i, H i →ₐ[k] A) (cover : ∀ a : A, ∃ (i : I) (x : H i), j i x = a)
  (ε : A →ₐ[k] k) (Δ : A →ₐ[k] A ⊗[k] A) (S : A →ₐ[k] A)
  (hε : ∀ i x, ε (j i x) = Coalgebra.counit (R := k) x)
  (hΔ : ∀ i x, Δ (j i x) =
    TensorProduct.map (j i).toLinearMap (j i).toLinearMap (Coalgebra.comul (R := k) x))
  (hS : ∀ i x, S (j i x) = j i (HopfAlgebra.antipode (R := k) x))

local notation "f[" i "]" => AlgHom.toLinearMap (j i)
local notation "F[" i "]" => TensorProduct.map f[i] f[i]
local notation "Δ₀" => Δ.toLinearMap
local notation "ε₀" => ε.toLinearMap
local notation "S₀" => S.toLinearMap

include hΔ in
private theorem exhaustiveComul_associative_left (i : I) (z : H i ⊗[k] H i) :
    TensorProduct.assoc k A A A ((Δ₀).rTensor A (F[i] z)) =
      TensorProduct.map f[i] F[i] (TensorProduct.assoc k (H i) (H i) (H i)
        ((Coalgebra.comul (R := k)).rTensor (H i) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hΔ]
    generalize Coalgebra.comul (R := k) x = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero, TensorProduct.zero_tmul]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul v w => simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, AlgHom.toLinearMap_apply]

include hΔ in
private theorem exhaustiveComul_associative_right (i : I) (z : H i ⊗[k] H i) :
    (Δ₀).lTensor A (F[i] z) =
      TensorProduct.map f[i] F[i] ((Coalgebra.comul (R := k)).lTensor (H i) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hΔ]

include hε in
private theorem exhaustiveCounit_rightTensor (i : I) (z : H i ⊗[k] H i) :
    (ε₀).rTensor A (F[i] z) =
      TensorProduct.map LinearMap.id f[i] ((Coalgebra.counit (R := k)).rTensor (H i) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_apply, hε]

include hε in
private theorem exhaustiveCounit_leftTensor (i : I) (z : H i ⊗[k] H i) :
    (ε₀).lTensor A (F[i] z) =
      TensorProduct.map f[i] LinearMap.id ((Coalgebra.counit (R := k)).lTensor (H i) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_apply, hε]

include hS in
private theorem exhaustiveAntipode_rightTensor (i : I) (z : H i ⊗[k] H i) :
    LinearMap.mul' k A ((S₀).rTensor A (F[i] z)) =
      j i (LinearMap.mul' k (H i) ((HopfAlgebra.antipode (R := k)).rTensor (H i) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, hS, map_mul]

include hS in
private theorem exhaustiveAntipode_leftTensor (i : I) (z : H i ⊗[k] H i) :
    LinearMap.mul' k A ((S₀).lTensor A (F[i] z)) =
      j i (LinearMap.mul' k (H i) ((HopfAlgebra.antipode (R := k)).lTensor (H i) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, hS, map_mul]

/-- The extended operations define a Hopf algebra on the full union. -/
def hopfAlgebraOfExhaustiveOperations : HopfAlgebra k A := by
  letI : Coalgebra k A :=
    { counit := ε₀
      comul := Δ₀
      coassoc := by
        apply LinearMap.ext
        intro a
        obtain ⟨i, x, rfl⟩ := cover a
        change TensorProduct.assoc k A A A ((Δ₀).rTensor A (Δ (j i x))) =
          (Δ₀).lTensor A (Δ (j i x))
        rw [hΔ, exhaustiveComul_associative_left j Δ hΔ, exhaustiveComul_associative_right j Δ hΔ,
          Coalgebra.coassoc_apply]
      rTensor_counit_comp_comul := by
        apply LinearMap.ext
        intro a
        obtain ⟨i, x, rfl⟩ := cover a
        change (ε₀).rTensor A (Δ (j i x)) = (1 : k) ⊗ₜ[k] j i x
        rw [hΔ, exhaustiveCounit_rightTensor j ε hε, Coalgebra.rTensor_counit_comul,
          TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
      lTensor_counit_comp_comul := by
        apply LinearMap.ext
        intro a
        obtain ⟨i, x, rfl⟩ := cover a
        change (ε₀).lTensor A (Δ (j i x)) = j i x ⊗ₜ[k] (1 : k)
        rw [hΔ, exhaustiveCounit_leftTensor j ε hε, Coalgebra.lTensor_counit_comul,
          TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply] }
  letI : Bialgebra k A := Bialgebra.mk' k A ε.map_one (fun {a b} => ε.map_mul a b)
    Δ.map_one (fun {a b} => Δ.map_mul a b)
  exact
    { antipode := S₀
      mul_antipode_rTensor_comul := by
        apply LinearMap.ext
        intro a
        obtain ⟨i, x, rfl⟩ := cover a
        change LinearMap.mul' k A ((S₀).rTensor A (Δ (j i x))) = algebraMap k A (ε (j i x))
        rw [hΔ, exhaustiveAntipode_rightTensor j S hS, HopfAlgebra.mul_antipode_rTensor_comul_apply,
          (j i).commutes, hε]
      mul_antipode_lTensor_comul := by
        apply LinearMap.ext
        intro a
        obtain ⟨i, x, rfl⟩ := cover a
        change LinearMap.mul' k A ((S₀).lTensor A (Δ (j i x))) = algebraMap k A (ε (j i x))
        rw [hΔ, exhaustiveAntipode_leftTensor j S hS, HopfAlgebra.mul_antipode_lTensor_comul_apply,
          (j i).commutes, hε] }

end

end EValuesFactorization
