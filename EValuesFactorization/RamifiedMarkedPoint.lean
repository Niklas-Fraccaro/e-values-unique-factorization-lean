import EValuesFactorization.WideRamificationBaseChange

/-! Ordinary marked points transport through Kummer refinements. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

variable (k : Type*) [Field k] {q r : ℕ}
  {S : Type*} [CommRing S] [Algebra (LaurentPolynomial k) S]
  [Algebra k S] [IsScalarTower k (LaurentPolynomial k) S]

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k

variable (p : RamifiedRelativeStage k q S →ₐ[k] k)
  (hp : p.comp (IsScalarTower.toAlgHom k (RamifiedLogBase k q) (RamifiedRelativeStage k q S)) =
    ramifiedLogMarkedPoint k q)

include hp in
theorem ramifiedMarkedPoint_tmul (s : S) (b : Q q) :
    p (s ⊗ₜ[R] b) = p (s ⊗ₜ[R] (1 : Q q)) * ramifiedLogMarkedPoint k q b := by
  have he : p ((1 : S) ⊗ₜ[R] b) = ramifiedLogMarkedPoint k q b :=
    DFunLike.congr_fun hp b
  have hm : (s ⊗ₜ[R] b : P q S) = (s ⊗ₜ[R] (1 : Q q)) * ((1 : S) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hm, map_mul, he]

variable (hqr : q ∣ r)

/-- The marked point at degree q extends to degree r via the common ground-fiber point. -/
def ramifiedMarkedPoint_refine : P r S →ₐ[k] k := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  letI : Algebra (Q q) k := (ramifiedLogMarkedPoint k q).toRingHom.toAlgebra
  letI : IsScalarTower k (Q q) k := IsScalarTower.of_algHom (ramifiedLogMarkedPoint k q)
  let pA : Q r →ₐ[Q q] k :=
    { (ramifiedLogMarkedPoint k r).toRingHom with
      commutes' := DFunLike.congr_fun (ramifiedLogMarkedPoint_natural k hqr) }
  let pP : P q S →ₐ[Q q] k :=
    { p.toRingHom with commutes' := DFunLike.congr_fun hp }
  let E := ramifiedRelativeBaseChangeEquiv k hqr (S := S)
  exact ((Algebra.TensorProduct.lift pA pP (fun _ _ => Commute.all _ _)).restrictScalars k).comp
    (E.symm.restrictScalars k).toAlgHom

theorem ramifiedMarkedPoint_refine_tmul (s : S) (b : Q r) :
    ramifiedMarkedPoint_refine k p hp hqr (s ⊗ₜ[R] b) =
      ramifiedLogMarkedPoint k r b * p (s ⊗ₜ[R] (1 : Q q)) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  letI : Algebra (Q q) k := (ramifiedLogMarkedPoint k q).toRingHom.toAlgebra
  letI : IsScalarTower k (Q q) k := IsScalarTower.of_algHom (ramifiedLogMarkedPoint k q)
  let E := ramifiedRelativeBaseChangeEquiv k hqr (S := S)
  have hE : E.symm (s ⊗ₜ[R] b) = b ⊗ₜ[Q q] (s ⊗ₜ[R] (1 : Q q)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    change s ⊗ₜ[R] b = ramifiedRelativeBaseChangeEquiv k hqr (b ⊗ₜ[Q q] (s ⊗ₜ[R] (1 : Q q)))
    rw [ramifiedRelativeBaseChangeEquiv_tmul, map_one, one_mul]
  unfold ramifiedMarkedPoint_refine
  rw [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.restrictScalars_apply, hE,
    AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul]
  rfl

theorem ramifiedMarkedPoint_refine_over_base :
    (ramifiedMarkedPoint_refine k p hp hqr).comp (IsScalarTower.toAlgHom k (Q r) (P r S)) =
      ramifiedLogMarkedPoint k r := by
  apply AlgHom.ext
  intro b
  change ramifiedMarkedPoint_refine k p hp hqr ((1 : S) ⊗ₜ[R] b) = _
  rw [ramifiedMarkedPoint_refine_tmul]
  have h : p ((1 : S) ⊗ₜ[R] (1 : Q q)) = 1 := p.map_one
  rw [h, mul_one]

theorem ramifiedMarkedPoint_refine_restrict (x : P q S) :
    ramifiedMarkedPoint_refine k p hp hqr (ramifiedRelativeStageRefinement k hqr (AlgHom.id R S) x) = p x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s b =>
    change ramifiedMarkedPoint_refine k p hp hqr (s ⊗ₜ[R] ramifiedLogBaseRefinement k hqr b) = p (s ⊗ₜ[R] b)
    have hb : ramifiedLogMarkedPoint k r (ramifiedLogBaseRefinement k hqr b) =
        ramifiedLogMarkedPoint k q b := DFunLike.congr_fun (ramifiedLogMarkedPoint_natural k hqr) b
    rw [ramifiedMarkedPoint_refine_tmul, hb, mul_comm]
    exact (ramifiedMarkedPoint_tmul k p hp s b).symm

end

end EValuesFactorization
