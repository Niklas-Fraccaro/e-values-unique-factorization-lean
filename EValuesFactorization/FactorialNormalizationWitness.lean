import EValuesFactorization.GeometricIntegrality
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! A marked finite normalization supplies one witness for all scalar factoriality proofs. -/

namespace EValuesFactorization

open Function
open scoped TensorProduct

universe u

variable {k H N : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing N] [IsDomain N] [Algebra H N]

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

/-- The literal normalization carries a finite étale Hopf cover
that is factorial after extending scalars to any field. -/
def FactorialFiniteEtaleNormalization (k H N : Type u) [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [CommRing N] [IsDomain N] [Algebra H N] : Prop :=
  ∃ I : HopfAlgebra k N,
    letI : Algebra k N := I.toBialgebra.toAlgebra
    letI : HopfAlgebra k N := I
    ∃ j : H →ₐc[k] N,
      (j : H →ₐ[k] N).toRingHom = algebraMap H N ∧
      Injective j ∧ (j : H →ₐ[k] N).toRingHom.Finite ∧
      (letI : Algebra H N := (j : H →ₐ[k] N).toRingHom.toAlgebra; Algebra.Etale H N) ∧
      ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] N)

/-- The factoriality argument uses the Hopf structure and coordinate map
chosen by the marked normalization. -/
theorem factorialFiniteEtaleNormalization_of_markedCover (e : N →+* k)
    (hCover : ∃ I : HopfAlgebra k N,
      letI : Algebra k N := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k N := I
      ∃ j : H →ₐc[k] N,
        (j : H →ₐ[k] N).toRingHom = algebraMap H N ∧
        Injective j ∧ (j : H →ₐ[k] N).toRingHom.Finite ∧
        (Bialgebra.counitAlgHom k N).toRingHom = e ∧
        (letI : Algebra H N := (j : H →ₐ[k] N).toRingHom.toAlgebra; Algebra.Etale H N))
    (factorial : ∀ I : HopfAlgebra k N,
      letI : Algebra k N := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k N := I
      ∀ j : H →ₐc[k] N,
        (j : H →ₐ[k] N).toRingHom = algebraMap H N → Injective j →
        (j : H →ₐ[k] N).toRingHom.Finite →
        (Bialgebra.counitAlgHom k N).toRingHom = e →
        ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] N)) :
    FactorialFiniteEtaleNormalization k H N := by
  obtain ⟨I, j, hj, hInj, hFin, hMark, hEtale⟩ := hCover
  exact ⟨I, j, hj, hInj, hFin, hEtale, factorial I j hj hInj hFin hMark⟩

end EValuesFactorization
