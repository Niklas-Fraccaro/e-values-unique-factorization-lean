import EValuesFactorization.ConnectedProductChart
import WideE.TorsorBaseChange
import RegularRepresentation

/-! The regular connected product is a torsor under its given Hopf algebra. -/

noncomputable section

namespace EValuesFactorization

open WideE StrictEUnit
open scoped TensorProduct

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 90000

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [Algebra.FiniteType k H] in
private theorem regularProductCounit (h : H) : coactionCounit (Bialgebra.comulAlgHom k H h) = h := by
  let ε := Bialgebra.counitAlgHom k H
  let R := Algebra.TensorProduct.rid k k H
  have hCounit : (coactionCounit : H ⊗[k] H →ₐ[k] H) =
      R.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k H) ε) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    change Algebra.TensorProduct.lift (AlgHom.id k H) ((Algebra.ofId k H).comp ε)
      (fun _ _ => Commute.all _ _) (x ⊗ₜ[k] y) = R ((Algebra.TensorProduct.map (AlgHom.id k H) ε)
        (x ⊗ₜ[k] y))
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.comp_apply, Algebra.ofId_apply]
    change x * algebraMap k H (ε y) = ε y • x
    rw [Algebra.smul_def, mul_comm]
  have hε := Coalgebra.lTensor_counit_comul (R := k) h
  change Algebra.TensorProduct.map (AlgHom.id k H) ε (Bialgebra.comulAlgHom k H h) = h ⊗ₜ[k] 1 at hε
  rw [hCounit, AlgHom.comp_apply, hε]
  exact one_smul k h

private def regularHopfTorsor : AffineHopfTorsor k k H H := by
  letI : Nontrivial H := (bialgebra_base_injective (B := k) (H := H)).nontrivial
  refine ⟨Bialgebra.comulAlgHom k H, ?_, regularProductCounit, ?_, inferInstance, inferInstance⟩
  · intro h
    exact Coalgebra.coassoc_apply (R := k) h
  · have hEq : (fun x => relativeCandidateCanonical (Bialgebra.comulAlgHom k H) x) =
        fun x => hopfTranslationChart k H x := by
      funext x
      rfl
    change Function.Bijective (fun x => relativeCandidateCanonical (Bialgebra.comulAlgHom k H) x)
    rw [hEq]
    exact (hopfTranslationChart k H).bijective

/-- Base change of the regular torsor realizes the connected product with its
original constant group and right coaction. -/
theorem exists_connectedProductTorsor {B : Type*} [CommRing B] [Algebra k B] :
    ∃ T : AffineHopfTorsor k B (B ⊗[k] H) H,
      T.coaction.restrictScalars k = productConstantCoaction k B H := by
  let T := (regularHopfTorsor (k := k) (H := H)).baseChange (A := B)
  refine ⟨T, ?_⟩
  apply Algebra.TensorProduct.ext'
  intro a h
  change T.coaction (a ⊗ₜ[k] h) = _
  rw [productConstantCoaction_tmul, AffineHopfTorsor.baseChange_coaction_tmul]
  let e : ((B ⊗[k] H) ⊗[k] H) ≃ₐ[B] B ⊗[k] (H ⊗[k] H) := fiberMixedAssoc
  change e.symm (a ⊗ₜ[k] Bialgebra.comulAlgHom k H h) =
    (Algebra.TensorProduct.assoc k B H H).symm (a ⊗ₜ[k] Bialgebra.comulAlgHom k H h)
  generalize Bialgebra.comulAlgHom k H h = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y =>
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.assoc_symm_tmul]
    change a ⊗ₜ[k] (x ⊗ₜ[k] y) = fiberMixedAssoc ((a ⊗ₜ[k] x) ⊗ₜ[k] y)
    rw [fiberMixedAssoc_tmul]

end EValuesFactorization
