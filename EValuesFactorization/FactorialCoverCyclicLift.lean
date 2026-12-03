import EValuesFactorization.CoverRegularAction
import EValuesFactorization.FactorialHopfCoverComparison
import EValuesFactorization.FiniteKernelLiftUniqueness

/-! The factorial cover of a group with scalar units lifts its cyclic action. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k A B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]

set_option maxHeartbeats 850000 in
/-- Two Hopf endomorphisms of a connected finite cover agree if their
restrictions to the lower coordinate ring agree. -/
theorem eq_hopfEndomorphisms_of_finiteCover
    (j : A →ₐc[k] B) (hFin : (j : A →ₐ[k] B).toRingHom.Finite)
    {f g : B →ₐc[k] B} (h : f.comp j = g.comp j) : f = g := by
  letI : Module.Finite k (B ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j hFin
  exact bialgHom_eq_of_comp_eq_of_finiteHopfKernel j f g h

private theorem coverIterate_apply {H : Type u} [CommRing H] [HopfAlgebra k H]
    (θ : H →ₐc[k] H) (n : ℕ) (x : H) :
    coverGroupActionIterate θ n x = (θ : H → H)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change coverGroupActionIterate θ n (θ x) = (θ : H → H)^[n.succ] x
    rw [ih, Function.iterate_succ_apply]

set_option maxHeartbeats 1150000 in
/-- A downstairs generator whose order divides q lifts to the factorial
finite cover with order still dividing q. -/
theorem exists_cyclicLift_of_factorialFiniteHopfCover [UniqueFactorizationMonoid B]
    (j : A →ₐc[k] B) (hj : Injective j) (hFin : (j : A →ₐ[k] B).toRingHom.Finite)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A))
    (θ₀ : A →ₐc[k] A) {q : ℕ} (hq : 0 < q)
    (hθ₀ : coverGroupActionIterate θ₀ q = BialgHom.id k A) :
    ∃ θ : B →ₐc[k] B, (∀ a, θ (j a) = j (θ₀ a)) ∧
      coverGroupActionIterate θ q = BialgHom.id k B := by
  have hIter (a : A) : (θ₀ : A → A)^[q] a = a :=
    (coverIterate_apply θ₀ q a).symm.trans (DFunLike.congr_fun hθ₀ a)
  have hBij : Bijective θ₀ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hLeft (a : A) : (θ₀ : A → A)^[n] (θ₀ a) = a := by
      rw [← Function.iterate_succ_apply, ← hn]
      exact hIter a
    have hRight (a : A) : θ₀ ((θ₀ : A → A)^[n] a) = a := by
      have h := hIter a
      rw [hn] at h
      exact (Function.iterate_succ_apply' (θ₀ : A → A) n a).symm.trans h
    exact ⟨(show LeftInverse ((θ₀ : A → A)^[n]) θ₀ from hLeft).injective,
      (show RightInverse ((θ₀ : A → A)^[n]) θ₀ from hRight).surjective⟩
  let g := j.comp θ₀
  have hθFin : (θ₀ : A →ₐ[k] A).toRingHom.Finite := RingHom.Finite.of_surjective _ hBij.2
  have hGFin : (g : A →ₐ[k] B).toRingHom.Finite := hFin.comp hθFin
  obtain ⟨e, he⟩ := exists_equiv_of_factorialFiniteHopfCovers
    j g hj (hj.comp hBij.1) hFin hGFin hUnits
  let θ := e.toBialgHom
  have hθ (a : A) : θ (j a) = j (θ₀ a) := DFunLike.congr_fun he a
  have hComm (n : ℕ) (a : A) :
      coverGroupActionIterate θ n (j a) = j (coverGroupActionIterate θ₀ n a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      change coverGroupActionIterate θ n (θ (j a)) =
        j (coverGroupActionIterate θ₀ n (θ₀ a))
      rw [hθ, ih]
  refine ⟨θ, hθ, eq_hopfEndomorphisms_of_finiteCover j hFin (BialgHom.ext fun a => ?_)⟩
  exact (hComm q a).trans (congrArg j (DFunLike.congr_fun hθ₀ a))

end

end EValuesFactorization
