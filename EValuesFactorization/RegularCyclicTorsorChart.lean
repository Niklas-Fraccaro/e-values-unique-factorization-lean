import EValuesFactorization.RegularCyclicTorsorStep

/-! The deck action on any chosen product chart has the exact regular
cyclic multiplier and inherits the same period. -/

open scoped TensorProduct

namespace EValuesFactorization

open WideE

universe u

variable {k B S H : Type u} [Field k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [HopfAlgebra k H]

set_option maxHeartbeats 1300000 in
/-- Transport a geometric deck generator through a prescribed equivariant
product chart and read the actual multiplier used in the central lift. -/
theorem exists_regularCyclicTorsorChart (ρ₀ : S →ₐ[k] S ⊗[k] H)
    (e : S ≃ₐ[k] B ⊗[k] H)
    (he : ∀ a, productConstantCoaction k B H (e a) =
      Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k H) (ρ₀ a))
    (E : S ≃ₐ[k] S) (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) {q : ℕ}
    (hPeriod : E ^ q = 1)
    (hBase : ∀ a : B, E (e.symm (a ⊗ₜ[k] (1 : H))) = e.symm (ρ a ⊗ₜ[k] (1 : H)))
    (hE : ∀ a, ρ₀ (E a) = Algebra.TensorProduct.map E.toAlgHom (θ : H →ₐ[k] H) (ρ₀ a)) :
    ∃ σ : H →ₐ[k] B,
      (∀ a, e (E a) = regularCoverCoordinateStep ρ θ σ (e a)) ∧
      coverRegularMultiplier ρ θ σ q = (hopfPointOne : H →ₐ[k] B) := by
  let F : (B ⊗[k] H) ≃ₐ[k] B ⊗[k] H := (e.symm.trans E).trans e
  have hConj (a : S) : F (e a) = e (E a) := by
    change e (E (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  have hFBase (a : B) : F (a ⊗ₜ[k] (1 : H)) = ρ a ⊗ₜ[k] (1 : H) := by
    change e (E (e.symm (a ⊗ₜ[k] (1 : H)))) = _
    rw [hBase, e.apply_symm_apply]
  have hFE (z : B ⊗[k] H) : productConstantCoaction k B H (F z) =
      Algebra.TensorProduct.map F.toAlgHom (θ : H →ₐ[k] H) (productConstantCoaction k B H z) := by
    obtain ⟨a, rfl⟩ := e.surjective z
    rw [hConj, he, he, hE]
    let t : H →ₐ[k] H := θ
    have hMap : (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k H)).comp
        (Algebra.TensorProduct.map E.toAlgHom t) = (Algebra.TensorProduct.map F.toAlgHom t).comp
          (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k H)) := by
      rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
        AlgHom.id_comp, AlgHom.comp_id, show e.toAlgHom.comp E.toAlgHom = F.toAlgHom.comp e.toAlgHom
          from AlgHom.ext (fun u => (hConj u).symm)]
    exact DFunLike.congr_fun hMap (ρ₀ a)
  have hPow (n : ℕ) (a : S) : (F ^ n) (e a) = e ((E ^ n) a) := by
    induction n generalizing a with
    | zero => simp
    | succ n hn => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hConj, hn]
  have hFPeriod : F ^ q = 1 := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨a, rfl⟩ := e.surjective z
    rw [hPow, hPeriod]
    rfl
  obtain ⟨σ, hσ⟩ := exists_regularCoverCoordinateStep_of_equivariant F ρ θ hFBase hFE
  refine ⟨σ, fun a => (hConj a).symm.trans (DFunLike.congr_fun hσ _), ?_⟩
  exact coverRegularMultiplier_eq_one_of_coordinatePeriod F ρ θ σ hσ hFPeriod

end EValuesFactorization
