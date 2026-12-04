import Mathlib.RingTheory.Unramified.LocalRing

/-! Unramifiedness under the tensor transitions between normalization stages. -/

namespace EValuesFactorization

open scoped TensorProduct

/-- Unramifiedness at a prime survives a tensor transition at every prime
above it. Consequently a ramified upper prime contracts to a ramified lower
prime in a normalized tower assembled by base change. -/
theorem isUnramifiedAt_of_tensor_transition
    {R B D S : Type*} [CommRing R] [CommRing B] [CommRing D] [CommRing S]
    [Algebra R B] [Algebra R D] [Algebra R S] [Algebra B S] [IsScalarTower R B S]
    (e : B ⊗[R] D ≃ₐ[B] S)
    (p : Ideal D) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hpQ : p = Q.comap ((e.toAlgHom.restrictScalars R).comp
      Algebra.TensorProduct.includeRight))
    (hUnram : Algebra.IsUnramifiedAt R p) :
    Algebra.IsUnramifiedAt B Q := by
  let Dp := Localization.AtPrime p
  let SQ := Localization.AtPrime Q
  let f : D →ₐ[R] S := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let t := Localization.localRingHom p Q f.toRingHom hpQ
  have ht (x : D) : t (algebraMap D Dp x) = algebraMap S SQ (f x) :=
    Localization.localRingHom_to_map p Q f.toRingHom hpQ x
  let ψ : Dp →ₐ[R] SQ :=
    { __ := t
      commutes' r := by
        change t (algebraMap R Dp r) = algebraMap R SQ r
        rw [IsScalarTower.algebraMap_apply R D Dp, ht, f.commutes,
          ← IsScalarTower.algebraMap_apply R S SQ] }
  let j : S →ₐ[B] SQ := IsScalarTower.toAlgHom B S SQ
  letI : Algebra.FormallyUnramified R Dp := hUnram
  change Algebra.FormallyUnramified B SQ
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro T _ _ I hI g₁ g₂ he
  letI : Algebra R T := Algebra.compHom T (algebraMap R B)
  letI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hD : (g₁.restrictScalars R).comp ψ = (g₂.restrictScalars R).comp ψ := by
    apply Algebra.FormallyUnramified.comp_injective I hI
    ext x
    exact DFunLike.congr_fun he (ψ x)
  have hTensor : g₁.comp (j.comp e.toAlgHom) = g₂.comp (j.comp e.toAlgHom) := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext x
      have hx := DFunLike.congr_fun hD (algebraMap D Dp x)
      change g₁ (t (algebraMap D Dp x)) = g₂ (t (algebraMap D Dp x)) at hx
      rw [ht] at hx
      exact hx
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext Q.primeCompl
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun hTensor y

end EValuesFactorization
