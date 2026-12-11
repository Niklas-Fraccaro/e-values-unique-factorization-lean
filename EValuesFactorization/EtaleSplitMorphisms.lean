import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Pi

/-! Maps between split finite étale algebras are detected on an augmented fiber. -/

namespace EValuesFactorization

open scoped BigOperators

private theorem eq_zero_or_one_of_square_self {A : Type*} [CommRing A] [IsDomain A]
    {z : A} (hz : z * z = z) : z = 0 ∨ z = 1 :=
  (mul_eq_zero.mp (show z * (z - 1) = 0 by rw [mul_sub, mul_one, hz, sub_self])).imp_right sub_eq_zero.mp

/-- Two maps of split algebras over a domain agree if every coordinate agrees
under evaluation at an augmentation. -/
theorem splitAlgHom_eq_of_same_evaluation
    {k A I J : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Finite I]
    (r : A →ₐ[k] k) (f g : (I → A) →ₐ[A] (J → A))
    (h : ∀ x j, r (f x j) = r (g x j)) : f = g := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let u (i : I) : I → A := Pi.single i (1 : A)
  have hu (i : I) : u i * u i = u i := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [u]
    · simp [u, Pi.single_apply, hji, Ne.symm hji]
  have hu' (i : I) : f (u i) = g (u i) := by
    funext j
    have hf : f (u i) j * f (u i) j = f (u i) j := by
      simpa only [map_mul, Pi.mul_apply] using congrArg (fun y => f y j) (hu i)
    have hg : g (u i) j * g (u i) j = g (u i) j := by
      simpa only [map_mul, Pi.mul_apply] using congrArg (fun y => g y j) (hu i)
    have he := h (u i) j
    rcases eq_zero_or_one_of_square_self hf with hf | hf <;>
      rcases eq_zero_or_one_of_square_self hg with hg | hg <;> simpa [hf, hg] using he
  have hsum (x : I → A) : (∑ i, x i • u i) = x := by
    funext j
    simp [Finset.sum_apply, u, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  apply AlgHom.ext
  intro x
  calc
    f x = f (∑ i, x i • u i) := congrArg f (hsum x).symm
    _ = g (∑ i, x i • u i) := by simp only [map_sum, map_smul, hu']
    _ = g x := congrArg g (hsum x)

end EValuesFactorization
