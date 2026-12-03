import EValuesFactorization.PVRefinedMarkedFiber

/-! Scalar extension along an equivalence keeps the prescribed cover points. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

variable {k B Q S H : Type*} [CommRing k] [CommRing B] [CommRing Q]
  [CommRing S] [CommRing H] [Algebra k B] [Algebra k Q] [Algebra k S] [Algebra B S]
  [IsScalarTower k B S] [HopfAlgebra k H]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- After changing the base by an equivalence, the inclusion of the old
total algebra is an equivalence and keeps the original coaction. -/
theorem affineCover_baseChange_equivalence
    (X : AffineHopfTorsor k B S H) (e : B ≃ₐ[k] Q) :
    letI : Algebra B Q := e.toRingHom.toAlgebra
    letI : IsScalarTower k B Q := IsScalarTower.of_algHom e.toAlgHom
    let i := (Algebra.TensorProduct.includeRight : S →ₐ[B] Q ⊗[B] S).restrictScalars k
    ∃ c : (Q ⊗[B] S) ≃ₐ[k] S, c.symm.toAlgHom = i ∧
      ∀ a, (X.baseChange (A := Q)).coaction (i a) =
        Algebra.TensorProduct.map i (AlgHom.id k H) (X.coaction a) := by
  letI : Algebra B Q := e.toRingHom.toAlgebra
  letI : IsScalarTower k B Q := IsScalarTower.of_algHom e.toAlgHom
  intro i
  let v : B ≃ₐ[B] Q := {e.toRingEquiv with commutes' := fun _ => rfl}
  let cB : (Q ⊗[B] S) ≃ₐ[B] S :=
    (Algebra.TensorProduct.congr v.symm (AlgEquiv.refl : S ≃ₐ[B] S)).trans
      (Algebra.TensorProduct.lid B S)
  let c := cB.restrictScalars k
  have hC (a : S) : c (i a) = a := by
    change (Algebra.TensorProduct.lid B S)
      ((Algebra.TensorProduct.congr v.symm (AlgEquiv.refl : S ≃ₐ[B] S)) ((1 : Q) ⊗ₜ[B] a)) = a
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.lid_tmul, one_smul]
    rfl
  refine ⟨c, AlgHom.ext (fun a => c.injective ((c.apply_symm_apply a).trans (hC a).symm)), ?_⟩
  let U := X.baseChange (A := Q)
  intro a
  refine affineCoaction_transport_baseChange X (AlgEquiv.refl : (Q ⊗[B] S) ≃ₐ[Q] Q ⊗[B] S)
    U.coaction (AlgHom.id k H) i (fun _ => rfl) ?_ a
  intro z
  change U.coaction z =
    Algebra.TensorProduct.map (AlgHom.id k (Q ⊗[B] S)) (AlgHom.id k H) (U.coaction z)
  rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- Transporting the derivation through an equivariant equivalence keeps
the differential coaction of the same cover. -/
theorem exists_equivariantCoverDerivation_of_equiv
    {A : Type*} [CommRing A] [Algebra k A]
    (e : A ≃ₐ[k] S) (D : Derivation k S S)
    (ρ : S →ₐ[k] S ⊗[k] H) (σ : A →ₐ[k] A ⊗[k] H)
    (hρ : ∀ s, tensorDerivation D (ρ s) = ρ (D s))
    (hσ : ∀ s, σ (e.symm s) =
      Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k H) (ρ s)) :
    ∃ D' : Derivation k A A, (∀ a, e (D' a) = D (e a)) ∧
      ∀ a, tensorDerivation D' (σ a) = σ (D' a) := by
  let D' : Derivation k A A := Derivation.mk'
    (e.symm.toLinearMap.comp (D.toLinearMap.comp e.toLinearMap)) (by
      intro a b
      change e.symm (D (e (a * b))) = a • e.symm (D (e b)) + b • e.symm (D (e a))
      apply e.injective
      simp only [AlgEquiv.apply_symm_apply, map_mul, map_add, Derivation.leibniz, smul_eq_mul])
  have he (a : A) : e (D' a) = D (e a) := e.apply_symm_apply _
  have hSymm (s : S) : D' (e.symm s) = e.symm (D s) := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  let j := Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k H)
  have hj (z : S ⊗[k] H) : tensorDerivation D' (j z) = j (tensorDerivation D z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul s h =>
      simp only [j, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorDerivation_tmul]
      change D' (e.symm s) ⊗ₜ[k] h = e.symm (D s) ⊗ₜ[k] h
      rw [hSymm]
  refine ⟨D', he, ?_⟩
  intro a
  obtain ⟨s, rfl⟩ := e.symm.surjective a
  rw [hσ, hj, hρ, hSymm, hσ]

end EValuesFactorization
