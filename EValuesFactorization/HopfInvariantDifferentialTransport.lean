import WideE.HopfLieMap
import WideE.AdjointCentralizerTangent

/-! Cotangent pullbacks and invariant Lie derivatives give the same differential. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

variable {k A B C : Type*} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

/-- Invariant derivations are distinguished by evaluation at the identity. -/
theorem hopfInvariantDerivations_ext (D E : hopfInvariantDerivations k A)
    (h : ∀ a, Bialgebra.counitAlgHom k A (D.val a) = Bialgebra.counitAlgHom k A (E.val a)) :
    D = E := by
  let θ := hopfLieVectorInvariantDerivations (k := k) (H := A)
  apply θ.symm.injective
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := hopfCotangentProjection_surjective k A v
  rw [← hopfLieVectorInvariantDerivations_counit, ← hopfLieVectorInvariantDerivations_counit,
    θ.apply_symm_apply, θ.apply_symm_apply]
  exact h a

/-- Invariant derivation pullbacks compose contravariantly along Hopf maps. -/
theorem hopfInvariantDerivationsMap_comp_apply
    (f : A →ₐc[k] B) (g : B →ₐc[k] C) (D : hopfInvariantDerivations k C) :
    hopfInvariantDerivationsMap (g.comp f) D =
      hopfInvariantDerivationsMap f (hopfInvariantDerivationsMap g D) := by
  apply hopfInvariantDerivations_ext
  intro a
  simp only [hopfInvariantDerivationsMap_counit, BialgHom.comp_apply]

/-- The invariant derivation differential is the cotangent pullback under
the identity-point equivalences on the two Hopf groups. -/
theorem hopfInvariantDerivationsMap_eq_cotangentPullback (f : A →ₐc[k] B) :
    ⇑(hopfInvariantDerivationsMap f) =
      hopfLieVectorInvariantDerivations (k := k) (H := A) ∘
        hopfLiePullback (A := k) (f : A →ₐ[k] B) (BialgHomClass.counitAlgHom_comp f) ∘
        (hopfLieVectorInvariantDerivations (k := k) (H := B)).symm := by
  funext D
  let θ := hopfLieVectorInvariantDerivations (k := k) (H := B)
  apply hopfInvariantDerivations_ext
  intro a
  rw [hopfInvariantDerivationsMap_counit]
  change Bialgebra.counitAlgHom k B (D.val (f a)) =
    Bialgebra.counitAlgHom k A
      ((hopfLieVectorInvariantDerivations (k := k) (H := A)
        (hopfLiePullback (A := k) (f : A →ₐ[k] B) (BialgHomClass.counitAlgHom_comp f)
          (θ.symm D))).val a)
  rw [hopfLieVectorInvariantDerivations_counit, hopfLiePullback_projection,
    ← hopfLieVectorInvariantDerivations_counit, θ.apply_symm_apply]
  rfl

/-- A surjective cotangent pullback supplies every invariant Lie derivative. -/
theorem hopfInvariantDerivationsMap_surjective_of_cotangentPullback (f : A →ₐc[k] B)
    (hf : Surjective (hopfLiePullback (A := k) (f : A →ₐ[k] B) (BialgHomClass.counitAlgHom_comp f))) :
    Surjective (hopfInvariantDerivationsMap f) := by
  rw [hopfInvariantDerivationsMap_eq_cotangentPullback]
  exact (hopfLieVectorInvariantDerivations (k := k) (H := A)).surjective.comp
    (hf.comp (hopfLieVectorInvariantDerivations (k := k) (H := B)).symm.surjective)

/-- A bijective cotangent pullback identifies the Lie algebras by the
actual differential of the original Hopf map. -/
def hopfInvariantDerivationsEquiv_of_cotangentPullback (f : A →ₐc[k] B)
    (hf : Bijective (hopfLiePullback (A := k) (f : A →ₐ[k] B) (BialgHomClass.counitAlgHom_comp f))) :
    hopfInvariantDerivations k B ≃ₗ⁅k⁆ hopfInvariantDerivations k A :=
  LieEquiv.ofBijective (hopfInvariantDerivationsMap f) (by
    rw [hopfInvariantDerivationsMap_eq_cotangentPullback]
    exact (hopfLieVectorInvariantDerivations (k := k) (H := A)).bijective.comp
      (hf.comp (hopfLieVectorInvariantDerivations (k := k) (H := B)).symm.bijective))

@[simp]
theorem hopfInvariantDerivationsEquiv_of_cotangentPullback_apply (f : A →ₐc[k] B)
    (hf : Bijective (hopfLiePullback (A := k) (f : A →ₐ[k] B) (BialgHomClass.counitAlgHom_comp f)))
    (D : hopfInvariantDerivations k B) :
    hopfInvariantDerivationsEquiv_of_cotangentPullback f hf D = hopfInvariantDerivationsMap f D :=
  rfl

end

end EValuesFactorization
