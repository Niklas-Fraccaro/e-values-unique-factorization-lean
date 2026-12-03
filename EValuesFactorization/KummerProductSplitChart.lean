import EValuesFactorization.KummerSplitChart
import Mathlib.RingTheory.TensorProduct.Pi

/-! The deck product chart on the tensor square of Kummer and group coordinates. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

variable {k : Type*} [Field k] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "S" => KummerExtension k q

scoped instance kummerGroundScalarComm : SMulCommClass k (LaurentPolynomial k) (KummerExtension k q) where
  smul_comm a b x := by simp only [Algebra.smul_def]; ring

scoped instance kummerGroundScalarComm' : SMulCommClass (LaurentPolynomial k) k (KummerExtension k q) where
  smul_comm a b x := by simp only [Algebra.smul_def]; ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Tensoring by constant coordinates preserves the actual deck product
chart, with the connected coordinate group appearing in both legs. -/
theorem exists_kummerProductSplitChart (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (H : Type*) [CommRing H] [Algebra k H] :
    ∃ (d : Fin q → S →ₐ[R] S)
      (E : ((S ⊗[k] H) ⊗[R] (S ⊗[k] H)) ≃ₐ[S ⊗[k] H] (Fin q → (S ⊗[k] H) ⊗[k] H)),
      (∀ a b x y i, E ((a ⊗ₜ[k] x) ⊗ₜ[R] (b ⊗ₜ[k] y)) i =
        ((a * d i b) ⊗ₜ[k] x) ⊗ₜ[k] y) ∧
      (∀ i, d i (KummerExtension.power k q 1) =
        algebraMap k S (ζ ^ i.val) * KummerExtension.power k q 1) := by
  classical
  obtain ⟨e, he⟩ := exists_kummerSplitChart hq ζ hζ
  have hζq (i : Fin q) : (ζ ^ i.val) ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let d (i : Fin q) := kummerDeckFromRoot hq (ζ ^ i.val) (hζq i)
  let A := S ⊗[k] H
  let G := H ⊗[k] H
  let B := Fin q → A ⊗[k] H
  let E₀ : A ⊗[R] A ≃ₐ[k] (S ⊗[R] S) ⊗[k] G :=
    (Algebra.TensorProduct.tensorTensorTensorComm k R S H S H).restrictScalars k
  let E₁ : (S ⊗[R] S) ⊗[k] G ≃ₐ[k] G ⊗[k] (Fin q → S) :=
    (Algebra.TensorProduct.congr (e.restrictScalars k) (AlgEquiv.refl : G ≃ₐ[k] G)).trans
      (Algebra.TensorProduct.comm k (Fin q → S) G)
  let E₂ : G ⊗[k] (Fin q → S) ≃ₐ[k] (Fin q → G ⊗[k] S) :=
    Algebra.TensorProduct.piRight k k G (fun _ : Fin q => S)
  let E₃ : (Fin q → G ⊗[k] S) ≃ₐ[k] B :=
    AlgEquiv.piCongrRight (fun _ : Fin q => (Algebra.TensorProduct.comm k G S).trans
      (Algebra.TensorProduct.assoc k S H H).symm)
  let F : A ⊗[R] A ≃ₐ[k] B := E₀.trans (E₁.trans (E₂.trans E₃))
  have hF (a b : S) (x y : H) (i : Fin q) :
      F ((a ⊗ₜ[k] x) ⊗ₜ[R] (b ⊗ₜ[k] y)) i = ((a * d i b) ⊗ₜ[k] x) ⊗ₜ[k] y := by
    change (e (a ⊗ₜ[R] b) i ⊗ₜ[k] x) ⊗ₜ[k] y = _
    rw [he]
  have hComm : F.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[R] A) =
      (Algebra.ofId A B).restrictScalars k := by
    apply Algebra.TensorProduct.ext'
    intro a x
    funext i
    change F ((a ⊗ₜ[k] x) ⊗ₜ[R] ((1 : S) ⊗ₜ[k] (1 : H))) i =
      (a ⊗ₜ[k] x) ⊗ₜ[k] (1 : H)
    rw [hF, map_one, mul_one]
  let E : A ⊗[R] A ≃ₐ[A] B := {F.toRingEquiv with commutes' := AlgHom.congr_fun hComm}
  exact ⟨d, E, hF, fun i => kummerDeckFromRoot_coordinate hq _ _⟩

end EValuesFactorization
