import EValuesFactorization.CoverGroupTransitionSquare

/-! The quotient square for a cover over a literal lower-stage inclusion. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The lift of an inclusion respects the prescribed lower quotient. -/
theorem exists_coverHopfEmbedding_over_inclusion
    {k Q S A T K H J : Type} [Field k]
    [CommRing Q] [CommRing S] [CommRing A] [CommRing T] [Nontrivial A] [Nontrivial T]
    [CommRing K] [CommRing H] [CommRing J]
    [Algebra k Q] [Algebra k S] [Algebra k A] [Algebra k T]
    [Algebra Q S] [Algebra Q A] [Algebra Q T]
    [IsScalarTower k Q S] [IsScalarTower k Q A] [IsScalarTower k Q T]
    [HopfAlgebra k K] [HopfAlgebra k H] [HopfAlgebra k J]
    (X : AffineHopfTorsor k Q S K) (Y : AffineHopfTorsor k Q A H)
    (Z : AffineHopfTorsor k Q T J)
    (b : A →ₐ[Q] T) (j : S →ₐ[Q] A) (s : S →ₐ[Q] T)
    (π : K →ₐc[k] H) (g : K →ₐc[k] J) (hSquare : b.comp j = s)
    (hπ : ∀ x, Y.coaction (j x) =
      Algebra.TensorProduct.map (j.restrictScalars k) (π : K →ₐ[k] H) (X.coaction x))
    (hg : ∀ x, Z.coaction (s x) =
      Algebra.TensorProduct.map (s.restrictScalars k) (g : K →ₐ[k] J) (X.coaction x))
    (dQ : Derivation k Q Q) (dA : Derivation k A A) (dT : Derivation k T T)
    (hA : ∀ x, dA (algebraMap Q A x) = algebraMap Q A (dQ x))
    (hT : ∀ x, dT (algebraMap Q T x) = algebraMap Q T (dQ x))
    (hY : ∀ x, tensorDerivation dA (Y.coaction x) = Y.coaction (dA x))
    (hZ : ∀ x, tensorDerivation dT (Z.coaction x) = Z.coaction (dT x))
    (cT : ∀ x, dT x = 0 → ∃ c : k, algebraMap k T c = x)
    (hb : Function.Injective b) (hDiff : ∀ x, dT (b x) = b (dA x)) :
    ∃ v : H →ₐc[k] J, Function.Injective v ∧ v.comp π = g := by
  have hId (x : S) : X.coaction (AlgHom.id Q S x) =
      Algebra.TensorProduct.map (AlgHom.id k S) (AlgHom.id k K) (X.coaction x) := by
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply, AlgHom.id_apply]
  obtain ⟨v, hv, hvg⟩ := exists_coverHopfEmbedding_over_stageTransition X Y X Z
    (AlgHom.id Q S) b j s π (BialgHom.id k K) g
    (by simpa only [AlgHom.comp_id] using hSquare) hπ hId hg dQ dA dT hA hT hY hZ cT hb hDiff
  exact ⟨v, hv, by simpa only [BialgHom.comp_id] using hvg⟩

end EValuesFactorization
