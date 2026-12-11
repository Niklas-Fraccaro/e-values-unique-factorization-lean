import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Basic

/-! Étaleness of monogenic algebras with invertible derivative. -/

namespace EValuesFactorization

open Polynomial

universe u

private theorem aeval_add_squareZero {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (f : R[X]) (x y : B) (hy : y ^ 2 = 0) : aeval (x + y) f = aeval x f + y * aeval x f.derivative := by
  rw [← eval_map_algebraMap, Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap]
  rw [mul_comm _ y]

private theorem aeval_adjoinRoot_eq_zero {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (f : R[X]) (g : AdjoinRoot f →ₐ[R] B) : aeval (g (AdjoinRoot.root f)) f = 0 := by
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- Invertibility of the derivative at the universal root gives unique square-zero lifting. -/
theorem formallyEtale_adjoinRoot_of_unit_derivative {R : Type u} [CommRing R] (f : R[X])
    (hDerivative : IsUnit (aeval (AdjoinRoot.root f) f.derivative)) :
    Algebra.FormallyEtale R (AdjoinRoot f) := by
  constructor
  intro B _ _ I hI
  let r := Ideal.Quotient.mkₐ R I
  change Function.Bijective (r.comp : (AdjoinRoot f →ₐ[R] B) → AdjoinRoot f →ₐ[R] B ⧸ I)
  have hSq {d : B} (hd : d ∈ I) : d ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hI]
    exact Ideal.pow_mem_pow hd 2
  constructor
  · intro g₁ g₂ he
    let x := g₁ (AdjoinRoot.root f)
    let y := g₂ (AdjoinRoot.root f)
    let d := y - x
    have hxy : r x = r y := AlgHom.congr_fun he (AdjoinRoot.root f)
    have hd : d ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change r (y - x) = 0
      rw [map_sub, hxy, sub_self])
    have hy : x + d = y := by simp [d, add_sub_cancel_left]
    have h := aeval_add_squareZero f x d (hSq hd)
    rw [hy, aeval_adjoinRoot_eq_zero f g₁, aeval_adjoinRoot_eq_zero f g₂, zero_add] at h
    have hu : IsUnit (aeval x f.derivative) := by
      rw [aeval_algHom_apply]
      exact hDerivative.map g₁
    have hz : d = 0 := hu.mul_right_cancel (by rw [← h, zero_mul])
    exact AdjoinRoot.algHom_ext (sub_eq_zero.mp hz).symm
  · intro g
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g (AdjoinRoot.root f))
    have hx' : r x = g (AdjoinRoot.root f) := hx
    let a := aeval x f
    let b := aeval x f.derivative
    have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show r a = 0 from by
      simp only [a, ← aeval_algHom_apply r, hx', aeval_adjoinRoot_eq_zero])
    have hb : IsUnit (r b) := by
      change IsUnit (r (aeval x f.derivative))
      rw [← aeval_algHom_apply r, hx', aeval_algHom_apply]
      exact hDerivative.map g
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (-(↑hb.unit⁻¹ : B ⧸ I))
    have hv' : r v = -(↑hb.unit⁻¹ : B ⧸ I) := hv
    have hvI : b * v + 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show r (b * v + 1) = 0 from by
      rw [map_add, map_mul, hv', map_one, mul_neg, IsUnit.mul_val_inv, neg_add_cancel])
    have hd : v * a ∈ I := I.mul_mem_left v ha
    have hy : aeval (x + v * a) f = 0 := by
      rw [aeval_add_squareZero f x (v * a) (hSq hd)]
      change a + v * a * b = 0
      have hmul : (b * v + 1) * a = 0 := by
        rw [← Ideal.mem_bot, ← hI, pow_two]
        exact Ideal.mul_mem_mul hvI ha
      linear_combination hmul
    refine ⟨AdjoinRoot.liftHom f (x + v * a) hy, AdjoinRoot.algHom_ext ?_⟩
    change r (AdjoinRoot.liftHom f (x + v * a) hy (AdjoinRoot.root f)) = g (AdjoinRoot.root f)
    rw [AdjoinRoot.liftHom_root, map_add, show r (v * a) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hd,
      add_zero, hx']

/-- An algebra presented by one polynomial with a unit derivative is étale. -/
theorem etale_adjoinRoot_of_unit_derivative {R : Type u} [CommRing R] (f : R[X])
    (hDerivative : IsUnit (aeval (AdjoinRoot.root f) f.derivative)) : Algebra.Etale R (AdjoinRoot f) :=
  ⟨formallyEtale_adjoinRoot_of_unit_derivative f hDerivative, AdjoinRoot.finitePresentation f⟩

end EValuesFactorization
