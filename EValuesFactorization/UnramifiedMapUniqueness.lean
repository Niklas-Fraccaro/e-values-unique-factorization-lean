import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Unramified.Basic

/-! Two lifts to an integral affine ring are determined by their agreement at one point. -/

noncomputable section

namespace EValuesFactorization

/-- Two maps from an unramified extension into a noetherian domain agree
if they lift the same map on the base and agree after evaluation at a point. -/
theorem ringHom_eq_of_formallyUnramified_of_eval_eq
    {A S B E : Type*} [CommRing A] [CommRing S] [CommRing B] [CommRing E]
    [Nontrivial E] [IsNoetherianRing B] [IsDomain B]
    [Algebra A S] [Algebra.FormallyUnramified A S]
    (f g : S →+* B) (hBase : f.comp (algebraMap A S) = g.comp (algebraMap A S))
    (p : B →+* E) (hPoint : p.comp f = p.comp g) : f = g := by
  letI : Algebra A B := (f.comp (algebraMap A S)).toAlgebra
  let f' : S →ₐ[A] B := { toRingHom := f, commutes' := fun _ => rfl }
  let g' : S →ₐ[A] B :=
    { toRingHom := g, commutes' := fun a => (RingHom.congr_fun hBase a).symm }
  let I := RingHom.ker p
  have hI : ⨅ n : ℕ, I ^ n = ⊥ := I.iInf_pow_eq_bot_of_isDomain (RingHom.ker_ne_top p)
  have he : f' = g' := by
    apply Algebra.FormallyUnramified.ext_of_iInf I hI
    intro x
    apply Ideal.Quotient.eq.mpr
    change p (f x - g x) = 0
    rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun hPoint x
  exact congrArg AlgHom.toRingHom he

end EValuesFactorization
