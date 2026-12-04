import EValuesFactorization.DifferentialFrameQuotient
import Mathlib.RingTheory.Bialgebra.Equiv

/-! Relabel a torsor by an exact equivalence of its Hopf coordinates. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped TensorProduct

variable {k B P H J : Type*} [Field k]
  [CommRing B] [CommRing P] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P]
  [HopfAlgebra k H] [HopfAlgebra k J]

/-- The ground-algebra map associated to a torsor coaction. -/
def affineHopfCoactionOnGround (X : AffineHopfTorsor k B P H) : P →ₐ[k] P ⊗[k] H := by
  let c := X.coaction
  refine ⟨c.toRingHom, fun x => ?_⟩
  have h := IsScalarTower.algebraMap_apply k B P x
  change c (algebraMap k P x) = (algebraMap k P x) ⊗ₜ[k] (1 : H)
  rw [h]
  exact c.commutes (algebraMap k B x)

/-- In the ground-algebra coaction, relabel the group coordinates by the given map. -/
def affineHopfTransportedCoactionOnGround (X : AffineHopfTorsor k B P H) (e : H →ₐ[k] J) :
    P →ₐ[k] P ⊗[k] J :=
  (Algebra.TensorProduct.map (AlgHom.id k P) e).comp (affineHopfCoactionOnGround X)

set_option maxHeartbeats 1300000 in
/-- Transport only the group coordinates of a differential torsor, retaining
the total algebra, the derivation, and the precise coaction. -/
theorem exists_affineHopfTorsor_transportGroup
    (T : AffineHopfTorsor k B P H) (e : H ≃ₐc[k] J) (D : Derivation k P P)
    (hD : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a)) :
    ∃ U : AffineHopfTorsor k B P J,
      (∀ a, U.coaction a = Algebra.TensorProduct.map (AlgHom.id k P) e.toAlgEquiv.toAlgHom (T.coaction a)) ∧
      ∀ a, tensorDerivation D (U.coaction a) = U.coaction (D a) := by
  let e₀ := e.toAlgEquiv
  let f : P ⊗[k] H ≃ₐ[P] P ⊗[k] J := Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P) e₀
  let g : P ⊗[k] H →ₐ[B] P ⊗[k] J := Algebra.TensorProduct.map (AlgHom.id B P) e₀.toAlgHom
  let g₀ : P ⊗[k] H →ₐ[k] P ⊗[k] J := Algebra.TensorProduct.map (AlgHom.id k P) e₀.toAlgHom
  let ρ := g.comp T.coaction
  have hg (x : P ⊗[k] H) : g x = f x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul p a => rfl
  have hg₀ (x : P ⊗[k] H) : g x = g₀ x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul p a => rfl
  have hρ (a : P) : Algebra.TensorProduct.map (AlgHom.id B P) e₀.symm.toAlgHom (ρ a) =
      T.coaction a := by
    change ((Algebra.TensorProduct.map (AlgHom.id B P) e₀.symm.toAlgHom).comp g) (T.coaction a) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    have h : e₀.symm.toAlgHom.comp e₀.toAlgHom = AlgHom.id k H :=
      AlgHom.ext fun x => e₀.symm_apply_apply x
    rw [h, Algebra.TensorProduct.map_id]
    rfl
  obtain ⟨hΔ, hε⟩ := coactionIdentities_of_injective T (AlgHom.id B P) (fun _ _ h => h)
    e.symm.toBialgHom e.symm.injective ρ hρ
  have hC (x : P ⊗[B] P) : relativeCandidateCanonical ρ x = f (relativeCandidateCanonical T.coaction x) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      rw [relativeCandidateCanonical_tmul, relativeCandidateCanonical_tmul, map_mul]
      change (a ⊗ₜ[k] (1 : J)) * g (T.coaction b) =
        f (a ⊗ₜ[k] (1 : H)) * f (T.coaction b)
      have hLeft : f (a ⊗ₜ[k] (1 : H)) = a ⊗ₜ[k] (1 : J) := by
        change a ⊗ₜ[k] e₀ (1 : H) = _
        rw [map_one]
      rw [hg, hLeft]
  have hBij : Bijective (relativeCandidateCanonical ρ) := by
    rw [show (relativeCandidateCanonical ρ : P ⊗[B] P → P ⊗[k] J) =
      f ∘ relativeCandidateCanonical T.coaction from funext hC]
    exact f.bijective.comp T.canonical_bijective
  let U : AffineHopfTorsor k B P J :=
    ⟨ρ, hΔ, hε, hBij, T.faithfullyFlat, T.group_finiteType.equiv e₀⟩
  refine ⟨U, fun a => hg₀ (T.coaction a), ?_⟩
  exact differentialCoaction_of_injective T U (AlgHom.id B P) (fun _ _ h => h)
    e₀.symm.toAlgHom e₀.symm.injective D D hD (fun _ => rfl) hρ

end

end EValuesFactorization
