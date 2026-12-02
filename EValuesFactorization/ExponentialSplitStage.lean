import EValuesFactorization.LatticeFlat
import EValuesFactorization.LaurentSplitBaseChange

/-! Algebra coordinates for split exponential lattice enlargements. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex

local instance latticeGeometricStageAlgebra (H : AddSubgroup k) :
    Algebra k (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 650000 in
/-- Under a split exponent enlargement, the upper stage is a Laurent group algebra
over the lower stage. -/
def exponentialSplitStageAlgEquiv {H D : AddSubgroup k} (h : H ≤ D)
    {G : Type*} [AddCommGroup G] (e : H × G ≃+ D)
    (he : ∀ x : H, e (x, 0) = AddSubgroup.inclusion h x) :
    letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra D) :=
      exponentialSubgroupExtension h
    exponentialSubgroupAlgebra D ≃ₐ[exponentialSubgroupAlgebra H]
      AddMonoidAlgebra (exponentialSubgroupAlgebra H) G := by
  let R := exponentialSubgroupAlgebra H
  let A := exponentialSubgroupAlgebra D
  let P := AddMonoidAlgebra k H
  let M := AddMonoidAlgebra k (H × G)
  let i := addMonoidAlgebraProdIncl k H G
  letI : Algebra k R := (exponentialSubgroupAlgebra H).algebra
  letI : Algebra k A := (exponentialSubgroupAlgebra D).algebra
  letI : Algebra R A := exponentialSubgroupExtension h
  letI : Algebra P M := i.toRingHom.toAlgebra
  letI : IsScalarTower k R A := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    exact Subtype.ext rfl
  let eH := exponentialSubgroupEquiv H exponentialIndependence
  let eD := (AddMonoidAlgebra.domCongr k k e).trans
    (exponentialSubgroupEquiv D exponentialIndependence)
  let eP := addMonoidAlgebraProdEquiv k H G
  let eC := addMonoidAlgebraCoeffEquiv G eH.toRingEquiv
  have hmap : eD.toAlgHom.comp i = (IsScalarTower.toAlgHom k R A).comp eH.toAlgHom := by
    apply AddMonoidAlgebra.algHom_ext
    intro x
    change eD (i (AddMonoidAlgebra.single x 1)) = algebraMap R A (eH (AddMonoidAlgebra.single x 1))
    have hi : i (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single (x, 0) 1 :=
      Finsupp.mapDomain_single
    rw [hi]
    change exponentialSubgroupEquiv D exponentialIndependence
      (AddMonoidAlgebra.domCongr k k e (AddMonoidAlgebra.single (x, 0) 1)) =
      algebraMap R A (eH (AddMonoidAlgebra.single x 1))
    rw [AddMonoidAlgebra.domCongr_single, he]
    apply Subtype.ext
    change exponentialEval (Finsupp.mapDomain D.subtype
      (Finsupp.single (AddSubgroup.inclusion h x) (1 : k))) =
      exponentialEval (Finsupp.mapDomain H.subtype (Finsupp.single x (1 : k)))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl
  let t := eD.symm.toRingEquiv.trans (eP.toRingEquiv.trans eC)
  refine { toRingEquiv := t, commutes' := fun r => ?_ }
  obtain ⟨x, rfl⟩ := eH.surjective r
  have hx : eD (i x) = algebraMap R A (eH x) := DFunLike.congr_fun hmap x
  have hP : eP (i x) = AddMonoidAlgebra.single (0 : G) x := eP.commutes x
  change eC (eP (eD.symm (algebraMap R A (eH x)))) = AddMonoidAlgebra.single (0 : G) (eH x)
  rw [← hx, eD.symm_apply_apply, hP]
  exact addMonoidAlgebraCoeffEquiv_single_zero G eH.toRingEquiv x

end EValuesFactorization
