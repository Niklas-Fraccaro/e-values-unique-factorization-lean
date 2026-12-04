import EValuesFactorization.FactorialHopfCoverComparison
import EValuesFactorization.FiniteKernelLiftUniqueness

/-! The universal property of a factorial finite cover of an affine group
whose units are scalars. -/

namespace EValuesFactorization

open Function WideE

universe u

variable {k A B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]

/-- In coordinate rings, a universal connected finite cover receives a
unique Hopf map over the base from every connected finite cover. That map
is itself finite and injective. -/
def IsUniversalFiniteHopfCover (j : A →ₐc[k] B) : Prop :=
  Injective j ∧ (j : A →ₐ[k] B).toRingHom.Finite ∧
    ∀ (C : Type u) [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
      (g : A →ₐc[k] C), Injective g → (g : A →ₐ[k] C).toRingHom.Finite →
      ∃ f : C →ₐc[k] B, Injective f ∧ (f : C →ₐ[k] B).toRingHom.Finite ∧ f.comp g = j ∧
        ∀ f' : C →ₐc[k] B, f'.comp g = j → f' = f

/-- The factorial cover of a group with scalar units has the full universal
property for connected finite Hopf covers. -/
theorem isUniversalFiniteHopfCover_of_factorial [UniqueFactorizationMonoid B]
    (j : A →ₐc[k] B) (hj : Injective j) (hFin : (j : A →ₐ[k] B).toRingHom.Finite)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    IsUniversalFiniteHopfCover j := by
  refine ⟨hj, hFin, ?_⟩
  intro C _ _ _ _ g hg hgFin
  obtain ⟨f, hf, hfFin, hfComp⟩ :=
    exists_hopfLift_of_factorialFiniteHopfCover j g hj hg hFin hgFin hUnits
  letI : Module.Finite k (C ⧸ hopfKernelIdeal g) := coverKernel_finite_of_finite g hgFin
  exact ⟨f, hf, hfFin, hfComp, fun f' h =>
    bialgHom_eq_of_comp_eq_of_finiteHopfKernel g f' f (h.trans hfComp.symm)⟩

omit [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- A connected finite cover of the universal cover is an isomorphism.
The lift from universality is its inverse. -/
theorem IsUniversalFiniteHopfCover.bijective_of_finite
    {C : Type u} [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
    {j : A →ₐc[k] B} (h : IsUniversalFiniteHopfCover j)
    (g : B →ₐc[k] C) (hg : Injective g) (hgFin : (g : B →ₐ[k] C).toRingHom.Finite) :
    Bijective g := by
  obtain ⟨f, hf, _, hfComp, _⟩ :=
    h.2.2 C (g.comp j) (hg.comp h.1) (hgFin.comp h.2.1)
  letI : Module.Finite k (B ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j h.2.1
  have hInverse : f.comp g = BialgHom.id k B := by
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel j
    rw [BialgHom.comp_assoc, hfComp, BialgHom.id_comp]
  exact ⟨hg, fun x => ⟨f x, hf (DFunLike.congr_fun hInverse (f x))⟩⟩

end EValuesFactorization
