import EValuesFactorization.CoverGroupCoordinates

/-! A realized cover keeps the prescribed quotient under the stage transition. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 85000

set_option maxHeartbeats 1400000 in
/-- The lift uses the prescribed central coordinate map and the given stage
transition. A commuting square on the torsor algebras gives the same
commuting square on their affine differential Hopf coordinates. -/
theorem exists_coverHopfEmbedding_over_stageTransition
    {k Q A B S T H J K L : Type} [Field k]
    [CommRing Q] [CommRing A] [CommRing B] [CommRing S] [CommRing T] [Nontrivial B] [Nontrivial T]
    [CommRing H] [CommRing J] [CommRing K] [CommRing L]
    [Algebra k Q] [Algebra k A] [Algebra k B] [Algebra k S] [Algebra k T]
    [Algebra Q A] [Algebra Q B] [Algebra Q S] [Algebra Q T]
    [IsScalarTower k Q A] [IsScalarTower k Q B] [IsScalarTower k Q S] [IsScalarTower k Q T]
    [HopfAlgebra k H] [HopfAlgebra k J] [HopfAlgebra k K] [HopfAlgebra k L]
    (X : AffineHopfTorsor k Q A H) (Y : AffineHopfTorsor k Q B J)
    (V : AffineHopfTorsor k Q S K) (W : AffineHopfTorsor k Q T L)
    (a : A →ₐ[Q] S) (b : B →ₐ[Q] T) (j : A →ₐ[Q] B) (s : S →ₐ[Q] T)
    (π : H →ₐc[k] J) (u : H →ₐc[k] K) (t : K →ₐc[k] L)
    (hSquare : b.comp j = s.comp a)
    (hπ : ∀ x, Y.coaction (j x) =
      Algebra.TensorProduct.map (j.restrictScalars k) (π : H →ₐ[k] J) (X.coaction x))
    (hu : ∀ x, V.coaction (a x) =
      Algebra.TensorProduct.map (a.restrictScalars k) (u : H →ₐ[k] K) (X.coaction x))
    (ht : ∀ x, W.coaction (s x) =
      Algebra.TensorProduct.map (s.restrictScalars k) (t : K →ₐ[k] L) (V.coaction x))
    (dQ : Derivation k Q Q) (dB : Derivation k B B) (dT : Derivation k T T)
    (hB : ∀ x, dB (algebraMap Q B x) = algebraMap Q B (dQ x))
    (hT : ∀ x, dT (algebraMap Q T x) = algebraMap Q T (dQ x))
    (hY : ∀ x, tensorDerivation dB (Y.coaction x) = Y.coaction (dB x))
    (hW : ∀ x, tensorDerivation dT (W.coaction x) = W.coaction (dT x))
    (cT : ∀ x, dT x = 0 → ∃ c : k, algebraMap k T c = x)
    (hb : Function.Injective b) (hDiff : ∀ x, dT (b x) = b (dB x)) :
    ∃ v : J →ₐc[k] L, Function.Injective v ∧ v.comp π = t.comp u := by
  letI : Module.FaithfullyFlat Q T := W.faithfullyFlat
  let m : Function.Bijective (pvConstantMultiplication dQ dT hT) :=
    pvConstantMultiplication_bijective_of_chart dQ dT hT W.chart
      (affineTorsorChart_differential W dQ dT hT hW) cT
  letI := pvConstantHopfStructureOfTorsor W dQ dT hT hW cT
  let e := pvConstantHopfEquivOfTorsor W dQ dT hT hW cT
  obtain ⟨v, hv, hV⟩ := exists_coverHopfToPVConstants
    (k := k) (B := Q) (A := B) (V := T) (H := J) Y dQ dB dT hB hT hY m cT b hb hDiff
  let l := e.symm.toBialgHom.comp v
  refine ⟨l, e.symm.injective.comp hv, ?_⟩
  have hOld (x : H) : (e (t (u x)) : T ⊗[Q] T) =
      Algebra.TensorProduct.map (b.comp j) (b.comp j) (X.chart ((1 : A) ⊗ₜ[k] x)) := by
    rw [pvConstantHopfEquivOfTorsor_coe, ← coverTorsorChart_natural V W s t ht (u x),
      ← coverTorsorChart_natural X V a u hu x, hSquare]
    have hMap : Algebra.TensorProduct.map (s.comp a) (s.comp a) =
        (Algebra.TensorProduct.map s s).comp (Algebra.TensorProduct.map a a) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply]
    rw [hMap, AlgHom.comp_apply]
  have hL : ∀ x, e (t (u x)) = v (π x) :=
    coverHopfToPVConstants_over X Y j π hπ b dQ dT hT (fun x => e (t (u x))) v hOld hV
  apply BialgHom.ext
  intro x
  change e.symm (v (π x)) = t (u x)
  exact (congrArg e.symm (hL x).symm).trans (e.toAlgEquiv.symm_apply_apply (t (u x)))

end EValuesFactorization
