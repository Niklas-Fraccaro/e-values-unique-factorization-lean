import EValuesFactorization.OrbitCurveLocalRing
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial curve identities descend from closed-point calculations. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Polynomial TensorProduct
universe u

variable {k A C : Type u} [Field k] [IsAlgClosed k] [Infinite k]
  [CommRing A] [Algebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing C] [Algebra k C] [IsDomain C] [Algebra.FiniteType k C]

local notation "T" => (A ⊗[k] C)

set_option maxHeartbeats 1300000 in
/-- Two polynomial functions of the translated curve agree if they agree at
every pair of closed parameters and every nonzero value of the curve parameter. -/
theorem polynomial_eq_of_tensorPoint_aeval_eq (f g : T[X])
    (h : ∀ s : k, s ≠ 0 → ∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k,
      tensorPoint p q (Polynomial.aeval (algebraMap k T s) f) =
        tensorPoint p q (Polynomial.aeval (algebraMap k T s) g)) : f = g := by
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType A T := Algebra.FiniteType.baseChange (R := k) A
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hAll (p : T →ₐ[k] k) :
      p = tensorPoint (p.comp Algebra.TensorProduct.includeLeft) (p.comp Algebra.TensorProduct.includeRight) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul]
    change p (a ⊗ₜ[k] b) = p (a ⊗ₜ[k] (1 : C)) * p ((1 : A) ⊗ₜ[k] b)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hMap (p : T →ₐ[k] k) : f.map p.toRingHom = g.map p.toRingHom := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Set.infinite_univ : (Set.univ : Set k).Infinite).diff (Set.finite_singleton 0)).mono ?_
    intro s hs
    have hs₀ : s ≠ 0 := by simpa only [Set.mem_singleton_iff] using hs.2
    have hCompat : (algebraMap k k).comp p.toRingHom = p.toRingHom.comp (algebraMap T T) :=
      RingHom.ext fun _ => rfl
    have hEval (a : T[X]) : Polynomial.eval s (a.map p.toRingHom) =
        p (Polynomial.aeval (algebraMap k T s) a) := by
      have he := (Polynomial.map_aeval_eq_aeval_map hCompat a (algebraMap k T s)).symm
      change Polynomial.aeval (p (algebraMap k T s)) (a.map p.toRingHom) =
        p (Polynomial.aeval (algebraMap k T s) a) at he
      rw [show p (algebraMap k T s) = s from p.commutes s] at he
      exact he
    change Polynomial.eval s (f.map p.toRingHom - g.map p.toRingHom) = 0
    rw [Polynomial.eval_sub, hEval, hEval, sub_eq_zero]
    have he := h s hs₀ (p.comp Algebra.TensorProduct.includeLeft) (p.comp Algebra.TensorProduct.includeRight)
    rw [← hAll p] at he
    exact he
  apply Polynomial.ext
  intro n
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_eq_zero_at_points (k := k)
  intro p
  rw [map_sub, sub_eq_zero]
  simpa only [Polynomial.coeff_map] using congrArg (fun a : k[X] => a.coeff n) (hMap p)

end

end EValuesFactorization
