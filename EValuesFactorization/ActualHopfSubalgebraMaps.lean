import WideE.GaloisKernelReduction
import WideE.HopfSubalgebra

/-! Images and inclusions of the literal Hopf coordinate subalgebras. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k C H : Type*} [Field k]
  [CommRing C] [HopfAlgebra k C] [CommRing H] [HopfAlgebra k H]

/-- The algebraic image of a Hopf map is stable under the ambient
comultiplication and antipode. -/
theorem isHopfSubalgebra_bialgHom_range (f : H →ₐc[k] C) :
    IsHopfSubalgebra (f : H →ₐ[k] C).range := by
  let a : H →ₐ[k] C := f
  let S := a.range
  let b := a.rangeRestrict
  have hb : S.val.comp b = a := rfl
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := x.property
    refine ⟨Algebra.TensorProduct.map b b (Bialgebra.comulAlgHom k H y), ?_⟩
    change ((Algebra.TensorProduct.map S.val S.val).comp (Algebra.TensorProduct.map b b))
      (Bialgebra.comulAlgHom k H y) = Bialgebra.comulAlgHom k C x.val
    rw [← Algebra.TensorProduct.map_comp, hb]
    exact (CoalgHomClass.map_comp_comul_apply (R := k) f y).trans
      (congrArg (Bialgebra.comulAlgHom k C) hy)
  · intro x
    obtain ⟨y, hy⟩ := x.property
    refine ⟨hopfAntipodeAlgHom k H y, ?_⟩
    letI : Group (C →ₐ[k] C) := hopfPointGroup
    letI : Group (H →ₐ[k] C) := hopfPointGroup
    have h : (hopfAntipodeAlgHom k C).comp a = a.comp (hopfAntipodeAlgHom k H) :=
      (hopfPointPrecompose (A := C) f).map_inv (AlgHom.id k C)
    exact (AlgHom.congr_fun h y).symm.trans (congrArg (hopfAntipodeAlgHom k C) hy)

/-- Restrict the codomain of a Hopf map to a Hopf subalgebra containing its image. -/
def bialgHom_codRestrictHopfSubalgebra
    (f : H →ₐc[k] C) {S : Subalgebra k C} (hS : IsHopfSubalgebra S)
    (hf : ∀ x : H, f x ∈ S) :
    letI : HopfAlgebra k S := hS.hopfAlgebra
    H →ₐc[k] S := by
  letI : HopfAlgebra k S := hS.hopfAlgebra
  let i := hS.bialgHom
  let a := (f : H →ₐ[k] C).codRestrict S hf
  have ha : S.val.comp a = (f : H →ₐ[k] C) := rfl
  refine BialgHom.ofAlgHom a (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · exact AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp f) x
  · let W := Algebra.TensorProduct.map S.val S.val
    change Algebra.TensorProduct.map a a (Bialgebra.comulAlgHom k H x) = Bialgebra.comulAlgHom k S (a x)
    apply tensorAlgHom_injective S.val S.val Subtype.val_injective Subtype.val_injective
    calc
      W (Algebra.TensorProduct.map a a (Bialgebra.comulAlgHom k H x)) =
          (Algebra.TensorProduct.map (f : H →ₐ[k] C) (f : H →ₐ[k] C)) (Bialgebra.comulAlgHom k H x) := by
        change (W.comp (Algebra.TensorProduct.map a a)) (Bialgebra.comulAlgHom k H x) = _
        rw [← Algebra.TensorProduct.map_comp, ha]
      _ = Bialgebra.comulAlgHom k C (f x) := CoalgHomClass.map_comp_comul_apply (R := k) f x
      _ = W (Bialgebra.comulAlgHom k S (a x)) :=
        (CoalgHomClass.map_comp_comul_apply (R := k) i (a x)).symm

/-- The map between nested Hopf subalgebras is the actual subtype inclusion. -/
def hopfSubalgebraInclusion {S D : Subalgebra k C}
    (hS : IsHopfSubalgebra S) (hD : IsHopfSubalgebra D) (h : S ≤ D) :
    letI : HopfAlgebra k S := hS.hopfAlgebra
    letI : HopfAlgebra k D := hD.hopfAlgebra
    S →ₐc[k] D := by
  letI : HopfAlgebra k S := hS.hopfAlgebra
  exact bialgHom_codRestrictHopfSubalgebra hS.bialgHom hD fun x => h x.property

@[simp]
theorem hopfSubalgebraInclusion_apply {S D : Subalgebra k C}
    (hS : IsHopfSubalgebra S) (hD : IsHopfSubalgebra D) (h : S ≤ D) (x : S) :
    letI : HopfAlgebra k S := hS.hopfAlgebra
    letI : HopfAlgebra k D := hD.hopfAlgebra
    hopfSubalgebraInclusion hS hD h x = ⟨x.val, h x.property⟩ := rfl

end

end EValuesFactorization
