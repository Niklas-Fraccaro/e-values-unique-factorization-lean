import EValuesFactorization.RelativeTensorBaseChange

/-! The absolute tensor chart of a ramified stage separates the relative
tensor square and the two copies of the ramified base. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {R S Q : Type*} [CommRing R] [CommRing S] [CommRing Q]
  [Algebra R S] [Algebra R Q]

local notation "P" => S ⊗[R] Q

local instance absoluteRelativeRightAlgebra : Algebra Q P :=
  Algebra.TensorProduct.rightAlgebra

local instance absoluteRelativeRightTower : IsScalarTower R Q P :=
  Algebra.TensorProduct.right_isScalarTower

local notation "T" => P ⊗[Q] P
local notation "D" => Q ⊗[R] Q

local instance absoluteRelativeBaseActions : SMulCommClass Q R P :=
  IsScalarTower.to_smulCommClass'

local instance absoluteRelativeTensorRing : CommRing T :=
  Algebra.TensorProduct.instCommRing

local instance absoluteBaseTensorRing : CommRing D :=
  Algebra.TensorProduct.instCommRing

local instance absoluteBaseTensorLeftAlgebra : Algebra Q D :=
  Algebra.TensorProduct.leftAlgebra

local instance absoluteRelativeTensorBaseAlgebra : Algebra Q T :=
  Algebra.TensorProduct.instAlgebra

local instance absoluteRelativeTotalTensorRing : CommRing (T ⊗[Q] D) :=
  Algebra.TensorProduct.instCommRing

local instance (priority := 2500) absoluteRelativeLeftAlgebra : Algebra P T :=
  Algebra.TensorProduct.leftAlgebra

local instance (priority := 2500) absoluteFullLeftAlgebra : Algebra P (P ⊗[R] P) :=
  Algebra.TensorProduct.leftAlgebra

local instance absoluteRelativeGroundAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra

local instance absoluteRelativeGroundTower : IsScalarTower R P T :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance absoluteRelativeTower : IsScalarTower Q P T :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private def absoluteRelativeSwap : P ≃ₐ[Q] Q ⊗[R] S :=
  { (Algebra.TensorProduct.comm R S Q).toRingEquiv with commutes' := fun _ => rfl }

/-- In the relative square the right copy of the base can be moved to the
left factor, leaving the original stage algebra on the right. -/
def relativeStageTensorLeftEquiv : T ≃ₐ[P] P ⊗[R] S :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P) absoluteRelativeSwap).trans
    (Algebra.TensorProduct.cancelBaseChange R Q P P S)

@[simp] theorem relativeStageTensorLeftEquiv_tmul (p : P) (s : S) (a : Q) :
    relativeStageTensorLeftEquiv (p ⊗ₜ[Q] (s ⊗ₜ[R] a)) = (a • p) ⊗ₜ[R] s := by
  change Algebra.TensorProduct.cancelBaseChange R Q P P S (p ⊗ₜ[Q] (a ⊗ₜ[R] s)) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The two copies of the ramified base in the absolute square are
independent. The first is also the base of the relative chart. -/
def absoluteRelativeTensorEquiv : P ⊗[R] P ≃ₐ[P] T ⊗[Q] D := by
  let e : P ⊗[R] P ≃ₐ[P] (P ⊗[R] S) ⊗[R] Q :=
    { (Algebra.TensorProduct.assoc R P S Q).symm.toRingEquiv with
      commutes' := fun p => by
        change (Algebra.TensorProduct.assoc R P S Q).symm (p ⊗ₜ[R] (1 : P)) =
          (p ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : Q)
        rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_symm_tmul] }
  let f : (P ⊗[R] S) ⊗[R] Q ≃ₐ[P] T ⊗[R] Q :=
    Algebra.TensorProduct.congr relativeStageTensorLeftEquiv.symm (AlgEquiv.refl : Q ≃ₐ[R] Q)
  let g : T ⊗[Q] D ≃ₐ[P] T ⊗[R] Q :=
    Algebra.TensorProduct.cancelBaseChange R Q P T Q
  exact e.trans (f.trans g.symm)

set_option maxHeartbeats 850000 in
@[simp] theorem absoluteRelativeTensorEquiv_tmul (p : P) (s : S) (a : Q) :
    absoluteRelativeTensorEquiv (p ⊗ₜ[R] (s ⊗ₜ[R] a)) =
      (p ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q))) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[R] a) := by
  let g := Algebra.TensorProduct.cancelBaseChange R Q P T Q
  apply g.injective
  change g (g.symm (relativeStageTensorLeftEquiv.symm (p ⊗ₜ[R] s) ⊗ₜ[R] a)) = _
  rw [g.apply_symm_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  congr 1

end EValuesFactorization
