import EValuesFactorization.GeometricIntegrality
import AlgebraicPoint
import Mathlib.RingTheory.Ideal.GoingUp

/-! Points of a finite-type affine algebra lift through an injective integral extension. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit

variable {k A S : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra k S] [Algebra.FiniteType k S]

/-- Lying over a maximal ideal gives a lift of the given algebraic point,
with equality of the evaluations themselves. -/
theorem exists_kPoint_lift_of_injective_integral (i : A →ₐ[k] S) (hi : Function.Injective i)
    (hIntegral : letI : Algebra A S := i.toRingHom.toAlgebra; Algebra.IsIntegral A S)
    (p : A →ₐ[k] k) : ∃ q : S →ₐ[k] k, q.comp i = p := by
  letI : Algebra A S := i.toRingHom.toAlgebra
  letI : Algebra.IsIntegral A S := hIntegral
  let m := RingHom.ker p.toRingHom
  have hp : Function.Surjective p := fun a => ⟨algebraMap k A a, p.commutes a⟩
  letI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective p.toRingHom hp
  have hker : RingHom.ker (algebraMap A S) ≤ m := by
    intro x hx
    change i x = 0 at hx
    have h : x = 0 := hi (hx.trans (map_zero i).symm)
    exact h.symm ▸ m.zero_mem
  obtain ⟨n, hn, hOver⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) m hker
  letI : n.IsMaximal := hn
  let q := maximalIdealPoint (k := k) n
  have hq : RingHom.ker q.toRingHom = n := maximalIdealPoint_ker n
  refine ⟨q, AlgHom.ext fun a => ?_⟩
  let z := a - algebraMap k A (p a)
  have hz : z ∈ m := by
    change p (a - algebraMap k A (p a)) = 0
    rw [map_sub p, p.commutes]
    exact sub_self _
  have hz' : i z ∈ n := by
    change z ∈ n.comap (algebraMap A S)
    rw [hOver]
    exact hz
  rw [← hq] at hz'
  change q (i (a - algebraMap k A (p a))) = 0 at hz'
  rw [map_sub i, i.commutes, map_sub q, q.commutes] at hz'
  exact sub_eq_zero.mp hz'

end EValuesFactorization
