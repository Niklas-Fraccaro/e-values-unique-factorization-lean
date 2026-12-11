import EValuesFactorization.EtaleIntegralClosure
import EValuesFactorization.IntegralDominantMap

/-! Fraction-field embeddings obtained from a splitting after base change. -/

namespace EValuesFactorization

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 850000 in
/-- If a finite étale domain splits after injective base change to another
domain, a factor of the splitting embeds its fraction field in the new one. -/
theorem finiteEtale_fractionEmbedding_of_splitBaseChange
    {R D T : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Module.Finite R D] [Algebra.Etale R D]
    [CommRing T] [IsDomain T] [Algebra R T]
    (hRT : Function.Injective (algebraMap R T)) {q : ℕ}
    (e : T ⊗[R] D ≃ₐ[T] (Fin q → T)) :
    letI : Algebra R (FractionRing D) := ((algebraMap D (FractionRing D)).comp (algebraMap R D)).toAlgebra
    letI : Algebra R (FractionRing T) := ((algebraMap T (FractionRing T)).comp (algebraMap R T)).toAlgebra
    Nonempty (FractionRing D →ₐ[R] FractionRing T) := by
  letI : Module.Flat R D := etale_flat_of_isNoetherianRing
  letI : Algebra R (FractionRing D) := ((algebraMap D (FractionRing D)).comp (algebraMap R D)).toAlgebra
  letI : Algebra R (FractionRing T) := ((algebraMap T (FractionRing T)).comp (algebraMap R T)).toAlgebra
  letI : IsScalarTower R D (FractionRing D) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R T (FractionRing T) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : D →ₐ[R] T ⊗[R] D := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective hRT
  have hq : Nonempty (Fin q) := by
    by_contra hn
    letI : IsEmpty (Fin q) := not_nonempty_iff.mp hn
    have h : e (j (0 : D)) = e (j 1) := Subsingleton.elim _ _
    exact zero_ne_one (hj (e.injective h))
  obtain ⟨i⟩ := hq
  let f : D →ₐ[R] T := ((Pi.evalAlgHom T (fun _ : Fin q => T) i).restrictScalars R).comp
    ((e.restrictScalars R).toAlgHom.comp j)
  have hf : Function.Injective f := ringHom_injective_of_integral_of_base_injective f.toRingHom (by
    have h : f.toRingHom.comp (algebraMap R D) = algebraMap R T := RingHom.ext fun a => f.commutes a
    rw [h]
    exact hRT)
  let g := (IsScalarTower.toAlgHom R T (FractionRing T)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective T (FractionRing T)).comp hf
  exact ⟨IsFractionRing.liftAlgHom hg⟩

end EValuesFactorization
