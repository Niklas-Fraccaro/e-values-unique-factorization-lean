import EValuesFactorization.PVRefinedMarkedFiber
import EValuesFactorization.CoverRefinementComposition

/-! Equivariance at a refinement follows from the original stage. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

section RefinedGenerators

variable {k S A H J : Type*} [Field k] [CommRing S] [CommRing A] [CommRing H] [CommRing J]
  [Algebra (LaurentPolynomial k) S] [Algebra k S] [IsScalarTower k (LaurentPolynomial k) S]
  [Algebra k A] [HopfAlgebra k H] [HopfAlgebra k J] {p r : ℕ}

local notation "R" => LaurentPolynomial k
local notation "P" => RamifiedRelativeStage k
local notation "Q" => RamifiedLogBase k

variable [Algebra (RamifiedLogBase k r) A] [IsScalarTower k (RamifiedLogBase k r) A]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- It suffices to check coaction compatibility on the image of the original
stage because that image generates the refined stage over the new base. -/
theorem coverCoaction_eq_of_refinement
    (hpr : p ∣ r)
    (X : AffineHopfTorsor k (Q r) (P r S) H) (Y : AffineHopfTorsor k (Q r) A J)
    (f : P r S →ₐ[Q r] A) (v : H →ₐc[k] J)
    (h : ∀ x : P p S, Y.coaction (f (ramifiedRelativeStageRefinement k hpr (AlgHom.id R S) x)) =
      Algebra.TensorProduct.map (f.restrictScalars k) (v : H →ₐ[k] J)
        (X.coaction (ramifiedRelativeStageRefinement k hpr (AlgHom.id R S) x))) :
    ∀ x, Y.coaction (f x) =
      Algebra.TensorProduct.map (f.restrictScalars k) (v : H →ₐ[k] J) (X.coaction x) := by
  letI : SMul k (P r S) := (inferInstance : Algebra k (P r S)).toSMul
  letI : SMul (Q r) (P r S) := (inferInstance : Algebra (Q r) (P r S)).toSMul
  letI : SMulCommClass k (Q r) (P r S) := ⟨fun a b x => by
    simp only [Algebra.smul_def]
    ac_rfl⟩
  letI : CommRing (P r S ⊗[k] H) :=
    Algebra.TensorProduct.instCommRing («R» := k) (A := P r S) (B := H)
  letI : Algebra (Q r) (P r S ⊗[k] H) :=
    Algebra.TensorProduct.leftAlgebra («R» := k) (S := Q r) (A := P r S) (B := H)
  letI : Algebra (Q r) (A ⊗[k] J) := Algebra.TensorProduct.leftAlgebra
  let g := Y.coaction.toRingHom.comp f.toRingHom
  let l := Algebra.TensorProduct.map (f.restrictScalars k) (v : H →ₐ[k] J)
  let z := l.toRingHom.comp X.coaction.toRingHom
  have hBase (b : Q r) : g (algebraMap (Q r) (P r S) b) = z (algebraMap (Q r) (P r S) b) := by
    change Y.coaction (f (algebraMap (Q r) (P r S) b)) = l (X.coaction (algebraMap (Q r) (P r S) b))
    rw [f.commutes, Y.coaction.commutes, X.coaction.commutes]
    change (algebraMap (Q r) A b ⊗ₜ[k] (1 : J)) = l (algebraMap (Q r) (P r S) b ⊗ₜ[k] (1 : H))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, f.commutes, map_one]
  have hl (s : S) : g (s ⊗ₜ[R] (1 : Q r)) = z (s ⊗ₜ[R] (1 : Q r)) := by
    have h' := h (s ⊗ₜ[R] (1 : Q p))
    simpa only [ramifiedRelativeStageRefinement, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_one] using h'
  intro x
  change g x = z x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s b =>
    have hmul : s ⊗ₜ[R] b = (s ⊗ₜ[R] (1 : Q r)) * algebraMap (Q r) (P r S) b := by
      change (s ⊗ₜ[R] b) = (s ⊗ₜ[R] (1 : Q r)) * ((1 : S) ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul, map_mul, map_mul, hl, hBase]

end RefinedGenerators

end EValuesFactorization
