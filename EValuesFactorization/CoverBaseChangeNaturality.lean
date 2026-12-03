import EValuesFactorization.WideRamificationBaseChange

/-! Changing the degree preserves inclusion of the prefactor algebras. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

variable (k : Type*) [Field k] {q r : ℕ} (hqr : q ∣ r)
  {S T : Type*} [CommRing S] [CommRing T] [Algebra (LaurentPolynomial k) S]
  [Algebra (LaurentPolynomial k) T]

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k

set_option maxHeartbeats 600000 in
/-- The identification after base change retains the given map of
prefactors. Both sides perform the identical Kummer substitution. -/
theorem ramifiedRelativeBaseChangeEquiv_natural (f : S →ₐ[R] T) :
    letI := ramifiedRefinementAlgebra k hqr
    (ramifiedRelativeBaseChangeEquiv k hqr («S» := T)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r))
          (ramifiedRelativeSameBaseMap k (q := q) f)) =
      (ramifiedRelativeSameBaseMap k (q := r) f).comp
        (ramifiedRelativeBaseChangeEquiv k hqr («S» := S)).toAlgHom := by
  letI := ramifiedRefinementAlgebra k hqr
  let g := ramifiedRelativeSameBaseMap k (q := q) f
  let G := ramifiedRelativeSameBaseMap k (q := r) f
  let E := ramifiedRelativeBaseChangeEquiv k hqr («S» := S)
  let F := ramifiedRelativeBaseChangeEquiv k hqr («S» := T)
  letI : Algebra (Q q) (P r T) := Algebra.compHom (P r T) (algebraMap (Q q) (Q r))
  letI : IsScalarTower (Q q) (Q r) (P r T) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Algebra.TensorProduct.ext'
  intro a x
  change F (a ⊗ₜ[Q q] g x) = G (E (a ⊗ₜ[Q q] x))
  induction x using TensorProduct.induction_on with
  | zero => simp only [TypedMaps.algHom_zero, TensorProduct.tmul_zero, TypedMaps.algEquiv_zero]
  | add x y hx hy =>
    simp only [TypedMaps.algHom_add, TensorProduct.tmul_add, TypedMaps.algEquiv_add, hx, hy]
  | tmul s b =>
    change F (a ⊗ₜ[Q q] (f s ⊗ₜ[R] b)) = G (E (a ⊗ₜ[Q q] (s ⊗ₜ[R] b)))
    rw [ramifiedRelativeBaseChangeEquiv_tmul, ramifiedRelativeBaseChangeEquiv_tmul]
    rfl

set_option maxHeartbeats 600000 in
/-- A square over the old degree remains commutative when the same
refinement is applied to its lower and upper stages. -/
theorem ramifiedRelativeBaseChangeEquiv_over_lower
    {A : Type*} [CommRing A] [Algebra (RamifiedLogBase k q) A]
    (s : S →ₐ[R] T) (j : P q S →ₐ[Q q] A) (f : A →ₐ[Q q] P q T)
    (hSquare : f.comp j = ramifiedRelativeSameBaseMap k (q := q) s) :
    letI := ramifiedRefinementAlgebra k hqr
    ((ramifiedRelativeBaseChangeEquiv k hqr («S» := T)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) f)).comp
        (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) j) =
      (ramifiedRelativeSameBaseMap k (q := r) s).comp
        (ramifiedRelativeBaseChangeEquiv k hqr («S» := S)).toAlgHom := by
  letI := ramifiedRefinementAlgebra k hqr
  rw [AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hSquare]
  exact ramifiedRelativeBaseChangeEquiv_natural k hqr s

end EValuesFactorization
