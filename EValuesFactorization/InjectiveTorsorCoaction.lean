import EValuesFactorization.CoverRealization

/-! Coaction identities reflected by a coordinate algebra inclusion. -/

open scoped TensorProduct

namespace EValuesFactorization

open WideE

section Tensor

variable {k B R P J H : Type*}
  [CommRing k] [CommRing B] [CommRing R] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k R] [Algebra k P] [Algebra k J] [Algebra k H]
  [Algebra B R] [Algebra B P] [IsScalarTower k B R] [IsScalarTower k B P]

/-- Tensoring coordinate inclusions preserves injectivity under the two
flatness assumptions for the underlying linear maps. -/
theorem tensorAlgMap_injective [Module.Flat k P] [Module.Flat k J]
    (i : R →ₐ[B] P) (j : J →ₐ[k] H) (hi : Function.Injective i)
    (hj : Function.Injective j) :
    Function.Injective (Algebra.TensorProduct.map i j) := by
  let F := Algebra.TensorProduct.map i j
  let r := i.restrictScalars k
  have h : (F.restrictScalars k).toLinearMap = TensorProduct.map r.toLinearMap j.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  change Function.Injective (F.restrictScalars k).toLinearMap
  rw [h]
  exact TensorProduct.map_injective_of_flat_flat _ _ hi hj

end Tensor

section Identities

variable {k B R P J H : Type*}
  [Field k] [CommRing B] [CommRing R] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k R] [Algebra k P]
  [Algebra B R] [Algebra B P] [IsScalarTower k B R] [IsScalarTower k B P]
  [HopfAlgebra k J] [HopfAlgebra k H]

local notation "M" => Algebra.TensorProduct.map

set_option maxHeartbeats 850000 in
/-- An equivariant pair of coordinate inclusions reflects both coaction
identities from the original torsor. -/
theorem coactionIdentities_of_injective (X : AffineHopfTorsor k B P H)
    (i : R →ₐ[B] P) (hi : Function.Injective i)
    (j : J →ₐc[k] H) (hj : Function.Injective j)
    (ρ : R →ₐ[B] R ⊗[k] J)
    (hρ : ∀ a, M i (j : J →ₐ[k] H) (ρ a) = X.coaction (i a)) :
    (∀ a, Algebra.TensorProduct.assoc k R J J
      (M (ρ.restrictScalars k) (AlgHom.id k J) (ρ a)) =
      M (AlgHom.id R R) (Bialgebra.comulAlgHom k J) (ρ a)) ∧
    ∀ a, coactionCounit (ρ a) = a := by
  let p := i.restrictScalars k
  let u : J →ₐ[k] H := j
  let r := ρ.restrictScalars k
  let t := X.coaction.restrictScalars k
  let F := M p u
  let G := M p (M u u)
  have hJ : Function.Injective u := hj
  have hFF : Function.Injective (M u u) := tensorAlgMap_injective u u hJ hJ
  have hG : Function.Injective G := tensorAlgMap_injective p (M u u) hi hFF
  have hBase : t.comp p = F.comp r := AlgHom.ext fun x => (hρ x).symm
  have hΔ : (Bialgebra.comulAlgHom k H).comp u =
      (M u u).comp (Bialgebra.comulAlgHom k J) :=
    (BialgHomClass.map_comp_comulAlgHom j).symm
  have hAssoc : (Algebra.TensorProduct.assoc k P H H).toAlgHom.comp (M F u) =
      G.comp (Algebra.TensorProduct.assoc k R J J).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro z c
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul x h => rfl
  have hL : (M t (AlgHom.id k H)).comp F = (M F u).comp (M r (AlgHom.id k J)) := by
    change (M t (AlgHom.id k H)).comp (M p u) = (M F u).comp (M r (AlgHom.id k J))
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id, AlgHom.id_comp, hBase]
  have hR : (M (AlgHom.id k P) (Bialgebra.comulAlgHom k H)).comp F =
      G.comp (M (AlgHom.id k R) (Bialgebra.comulAlgHom k J)) := by
    change (M (AlgHom.id k P) (Bialgebra.comulAlgHom k H)).comp (M p u) =
      (M p (M u u)).comp (M (AlgHom.id k R) (Bialgebra.comulAlgHom k J))
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.id_comp, AlgHom.comp_id, hΔ]
  constructor
  · intro a
    apply hG
    have h := X.coassociative (i a)
    change Algebra.TensorProduct.assoc k P H H (M t (AlgHom.id k H) (t (p a))) =
      M (AlgHom.id k P) (Bialgebra.comulAlgHom k H) (t (p a)) at h
    rw [show t (p a) = F (r a) from DFunLike.congr_fun hBase a] at h
    change ((Algebra.TensorProduct.assoc k P H H).toAlgHom.comp
      ((M t (AlgHom.id k H)).comp F)) (r a) =
      ((M (AlgHom.id k P) (Bialgebra.comulAlgHom k H)).comp F) (r a) at h
    rw [hL, hR, ← AlgHom.comp_assoc, hAssoc, AlgHom.comp_assoc] at h
    exact h
  · intro a
    apply hi
    have hε : (coactionCounit (k := k) (S := P) (H := H)).comp F =
        p.comp (coactionCounit (k := k) (S := R) (H := J)) := by
      apply Algebra.TensorProduct.ext'
      intro s h
      change p s * algebraMap k P (Bialgebra.counitAlgHom k H (u h)) =
        p (s * algebraMap k R (Bialgebra.counitAlgHom k J h))
      rw [map_mul, p.commutes,
        show Bialgebra.counitAlgHom k H (u h) = Bialgebra.counitAlgHom k J h from
          DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp j) h]
    have h := X.counital (i a)
    change coactionCounit (t (p a)) = p a at h
    rw [show t (p a) = F (r a) from DFunLike.congr_fun hBase a] at h
    change ((coactionCounit (k := k) (S := P) (H := H)).comp F) (r a) = p a at h
    rw [hε, AlgHom.comp_apply] at h
    exact h

end Identities

end EValuesFactorization
