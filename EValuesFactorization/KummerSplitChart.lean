import WideE.Kummer
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The two-coordinate algebra of a Kummer cover splits into its deck branches. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

variable {k : Type*} [Field k] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "S" => KummerExtension k q

private theorem kummerDeckRoot_aeval (a : k) (ha : a ^ q = 1) :
    Polynomial.aeval (algebraMap k S a * KummerExtension.power k q 1)
      (KummerExtension.polynomial k q) = 0 := by
  let z := KummerExtension.power k q 1
  rw [KummerExtension.aeval_polynomial, KummerExtension.algebraMap_coordinate]
  rw [mul_pow, ← map_pow, ha, map_one, one_mul, KummerExtension.coordinate_pow, sub_self]

/-- The Kummer deck transformation lifting multiplication of the new
coordinate by a specified root of unity. -/
def kummerDeckFromRoot (hq : 0 < q) (a : k) (ha : a ^ q = 1) : S →ₐ[R] S :=
  (AdjoinRoot.liftHom (KummerExtension.polynomial k q)
    (algebraMap k S a * KummerExtension.power k q 1) (kummerDeckRoot_aeval a ha)).comp
    (KummerExtension.adjoinRootEquiv k q hq).symm.toAlgHom

@[simp] theorem kummerDeckFromRoot_coordinate (hq : 0 < q) (a : k) (ha : a ^ q = 1) :
    kummerDeckFromRoot hq a ha (KummerExtension.power k q 1) =
      algebraMap k S a * KummerExtension.power k q 1 := by
  let e := KummerExtension.adjoinRootEquiv k q hq
  have he : e (AdjoinRoot.root (KummerExtension.polynomial k q)) = KummerExtension.power k q 1 :=
    KummerExtension.adjoinRootEquiv_root k q hq
  conv_lhs => rw [← he]
  change AdjoinRoot.liftHom _ _ (kummerDeckRoot_aeval a ha) (e.symm (e (AdjoinRoot.root _))) = _
  rw [e.symm_apply_apply, AdjoinRoot.liftHom_root]

private theorem kummerDeckRoot_pow (ζ : k) (hζ : IsPrimitiveRoot ζ q) (i : ℕ) :
    (ζ ^ i) ^ q = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- The deck evaluations give the product chart of the relative tensor
square of a Kummer extension. The Vandermonde determinant is a unit. -/
theorem exists_kummerSplitChart (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    ∃ e : (S ⊗[R] S) ≃ₐ[S] (Fin q → S), ∀ (a b : S) (i : Fin q),
      e (a ⊗ₜ[R] b) i = a * kummerDeckFromRoot hq (ζ ^ i.val) (kummerDeckRoot_pow ζ hζ i.val) b := by
  classical
  let z := KummerExtension.power k q 1
  let d (i : Fin q) := kummerDeckFromRoot hq (ζ ^ i.val) (kummerDeckRoot_pow ζ hζ i.val)
  let f₀ : S →ₐ[R] (Fin q → S) := (Algebra.ofId S (Fin q → S)).restrictScalars R
  let f₁ : S →ₐ[R] (Fin q → S) := Pi.algHom R _ d
  let fR := Algebra.TensorProduct.lift f₀ f₁ (fun a b => Commute.all _ _)
  let f : S ⊗[R] S →ₐ[S] (Fin q → S) := {
    toRingHom := fR.toRingHom
    commutes' := by
      intro a
      change fR (a ⊗ₜ[R] (1 : S)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl }
  have hEval (a b : S) (i : Fin q) : f (a ⊗ₜ[R] b) i = a * d i b := by
    change fR (a ⊗ₜ[R] b) i = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  let b₀ := (KummerExtension.basis k q hq).baseChange S
  let b₁ := Pi.basisFun S (Fin q)
  let V : Matrix (Fin q) (Fin q) k := Matrix.vandermonde (fun i => ζ ^ i.val)
  let D : Matrix (Fin q) (Fin q) S := Matrix.diagonal (fun j => z ^ j.val)
  have hMat : f.toLinearMap.toMatrix b₀ b₁ = (algebraMap k S).mapMatrix V * D := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    change f (b₀ j) i = _
    rw [show b₀ j = 1 ⊗ₜ[R] KummerExtension.power k q (j.val : ℤ) by
      simp [b₀], hEval, one_mul, ← KummerExtension.coordinate_pow, map_pow]
    change d i (KummerExtension.power k q 1) ^ j.val = _
    rw [show d i (KummerExtension.power k q 1) = algebraMap k S (ζ ^ i.val) * z from
      kummerDeckFromRoot_coordinate hq _ _, Matrix.mul_diagonal, mul_pow]
    change (algebraMap k S (ζ ^ i.val)) ^ j.val * z ^ j.val =
      algebraMap k S ((ζ ^ i.val) ^ j.val) * z ^ j.val
    simp only [map_pow]
  have hV : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  have hz : IsUnit z := by
    apply isUnit_of_mul_eq_one _ (KummerExtension.power k q (-1))
    change (T 1 : R) * T (-1) = 1
    rw [← T_add, add_neg_cancel, T_zero]
  have hD : IsUnit D := by
    have hInv (j : Fin q) : ∃ t : S, z ^ j.val * t = 1 :=
      isUnit_iff_exists_inv.mp (hz.pow _)
    choose g hg using hInv
    exact Matrix.isUnit_diagonal.mpr (isUnit_iff_exists_inv.mpr ⟨g, funext hg⟩)
  have hDet : IsUnit (f.toLinearMap.toMatrix b₀ b₁).det := by
    rw [hMat]
    exact (Matrix.isUnit_iff_isUnit_det _).mp ((hV.map (algebraMap k S).mapMatrix).mul hD)
  let E := LinearEquiv.ofIsUnitDet hDet
  have hBij : Function.Bijective f := E.bijective
  exact ⟨AlgEquiv.ofBijective f hBij, hEval⟩

end EValuesFactorization
