import EValuesFactorization.DerivedAdjointSimpleFactorLie
import EValuesFactorization.HopfTensorProductLift
import EValuesFactorization.GeometricIntegrality

/-! Adjoining a new simple adjoint factor to the product of other
factors is the literal binary tensor product of their coordinate rings. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

universe u v w

variable {k H : Type u} {ι : Type v} {η : Type w} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1300000 in
private theorem adjointFactorSup_lie_eq_zero {J : Type*}
    (M : DerivedAdjointMatrixImage k H ι) (I : LieIdeal k 𝔰) (hI : IsAtom I)
    (p : J → {K : LieIdeal k 𝔰 // IsAtom K}) (hp : ∀ j, (p j).val ≠ I)
    (d : J → ℕ) (b : ∀ j, Basis (Fin (d j)) k (p j).val)
    (D : Subalgebra k H) (hD : IsHopfSubalgebra D)
    (hSup : D = ⨆ j : J, M.simpleFactorBase (p j).val (b j)) (x : I) :
    letI := hD.hopfAlgebra
    hopfInvariantDerivationsMap hD.bialgHom x.val.val = 0 := by
  letI := hD.hopfAlgebra
  let s : Set H := ⋃ j : J, (M.simpleFactorBase (p j).val (b j) : Set H)
  have hSpan : Algebra.adjoin k s = D := by
    rw [hSup]
    change Algebra.adjoin k (⋃ j : J, (M.simpleFactorBase (p j).val (b j) : Set H)) = _
    rw [Algebra.adjoin_iUnion]
    simp only [Algebra.adjoin_eq]
  apply hopfLieRestriction_eq_zero_of_counit_on_generators D hD s hSpan
  intro a ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
  let E := M.simpleFactorBase (p j).val (b j)
  let hE := M.simpleFactorBase_isHopf (p j).val (p j).property (b j)
  letI := hE.hopfAlgebra
  have hComm (y : (p j).val) : ⁅x.val.val, y.val.val⁆ = 0 := by
    have hDis : Disjoint I (p j).val := hI.disjoint_of_ne (p j).property (Ne.symm (hp j))
    have hm : ⁅x.val, y.val⁆ ∈ I ⊓ (p j).val :=
      ⟨lie_mem_left k 𝔰 I x.val y.val x.property, lie_mem_right k 𝔰 (p j).val x.val y.val y.property⟩
    have h0 : ⁅x.val, y.val⁆ = 0 := (LieSubmodule.mem_bot _).mp (hDis.eq_bot ▸ hm)
    exact congrArg (fun z : 𝔰 => z.val) h0
  have hZero : hopfInvariantDerivationsMap hE.bialgHom x.val.val = 0 :=
    M.simpleFactorLieMap_eq_zero_of_bracket (p j).val (p j).property (b j) x.val.val hComm
  let u : E := ⟨a, hj⟩
  have he := hopfInvariantDerivationsMap_counit hE.bialgHom x.val.val u
  rw [hZero, ZeroMemClass.coe_zero, Derivation.zero_apply, map_zero] at he
  exact he.symm

set_option maxHeartbeats 1450000 in
/-- The product of a simple factor and the coordinate ring generated
by any finite list of other factors is injective in the original stage. -/
theorem simpleFactorTensorLift_injective {J : Type*}
    (M : DerivedAdjointMatrixImage k H ι) (hSplit : IsCompl 𝔰 (center k 𝔤))
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (bI : Basis η k I)
    (p : J → {K : LieIdeal k 𝔰 // IsAtom K}) (hp : ∀ j, (p j).val ≠ I)
    (d : J → ℕ) (b : ∀ j, Basis (Fin (d j)) k (p j).val)
    (D : Subalgebra k H) (hD : IsHopfSubalgebra D) [Algebra.FiniteType k D]
    (hSup : D = ⨆ j : J, M.simpleFactorBase (p j).val (b j)) :
    letI := hD.hopfAlgebra
    letI := (M.simpleFactorBase_isHopf I hI bI).hopfAlgebra
    Injective (hopfTensorProductLift (M.simpleFactorBase_isHopf I hI bI).bialgHom hD.bialgHom) := by
  let F := M.simpleFactorBase I bI
  let hF := M.simpleFactorBase_isHopf I hI bI
  letI := hF.hopfAlgebra
  letI := hD.hopfAlgebra
  letI : IsDomain F := Function.Injective.isDomain F.val Subtype.val_injective
  letI : IsDomain D := Function.Injective.isDomain D.val Subtype.val_injective
  letI : Algebra.FiniteType k F := (F.fg_iff_finiteType).mp
    (Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  letI : IsDomain (F ⊗[k] D) := tensorProduct_isDomain_of_isAlgClosed
  apply hopfTensorProductLift_injective_of_jointLie_lift
  intro a b₀
  let f := hopfInvariantDerivationsMap hF.bialgHom
  let g := hopfInvariantDerivationsMap hD.bialgHom
  let e := M.simpleFactorLieEquiv hSplit I hI bI
  obtain ⟨z, hz⟩ := hopfInvariantDerivationsMap_surjective_of_injective
    hD.bialgHom Subtype.val_injective b₀
  let x := e.symm (a - f z)
  have hx : f x.val.val = a - f z := by
    change e x = a - f z
    exact e.apply_symm_apply _
  have hx₀ : g x.val.val = 0 := M.adjointFactorSup_lie_eq_zero I hI p hp d b D hD hSup x
  exact ⟨z + x.val.val, by rw [LieHom.map_add, hx, add_comm (f z), sub_add_cancel], by
    rw [LieHom.map_add, hx₀, add_zero, hz]⟩

end
end EValuesFactorization.DerivedAdjointMatrixImage
