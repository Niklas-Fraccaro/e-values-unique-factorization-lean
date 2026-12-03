import EValuesFactorization.KummerCover
import WideE.GaloisKernelReduction
import Mathlib.RingTheory.TensorProduct.Quotient

/-! A regular multiplier with trivial adjoint image lies in the constant central kernel. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

universe u

variable {k Q H : Type u} [Field k] [CommRing Q] [CommRing H]
  [HopfAlgebra k Q] [HopfAlgebra k H]

/-- The kernel coordinate algebra is the base change along the counit. -/
def coverKernelBaseChangeEquiv (j : Q →ₐc[k] H) :
    letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q k := (Bialgebra.counitAlgHom k Q).toRingHom.toAlgebra
    (H ⧸ hopfKernelIdeal j) ≃ₐ[k] k ⊗[Q] H := by
  let j₀ : Q →ₐ[k] H := j
  let ε := Bialgebra.counitAlgHom k Q
  let I := RingHom.ker ε.toRingHom
  letI : Algebra Q H := j₀.toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom j₀
  letI : Algebra Q k := ε.toRingHom.toAlgebra
  letI : IsScalarTower k Q k := IsScalarTower.of_algHom ε
  have hε : Function.Surjective ε := fun c => ⟨algebraMap k Q c, ε.commutes c⟩
  let r := Ideal.quotientKerAlgEquivOfSurjective (f := ε) hε
  let e : (Q ⧸ I) ≃ₐ[Q] k := { r.toRingEquiv with commutes' := fun _ => rfl }
  let a := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot H I).restrictScalars k
  let b := (Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[Q] H) e).restrictScalars k
  let c := (Algebra.TensorProduct.comm Q H k).restrictScalars k
  exact (a.trans b).trans c

/-- The kernel of an étale group morphism is étale. -/
theorem coverKernel_etale_of_etale (j : Q →ₐc[k] H)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra; Algebra.Etale Q H) :
    Algebra.Etale k (H ⧸ hopfKernelIdeal j) := by
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : Algebra Q k := (Bialgebra.counitAlgHom k Q).toRingHom.toAlgebra
  letI : Algebra.Etale Q H := hEtale
  exact Algebra.Etale.of_equiv (coverKernelBaseChangeEquiv j).symm

/-- On a connected affine base, a regular multiplier in an étale kernel
is a single constant kernel point. -/
theorem exists_constant_coverKernelPoint_of_kernelEtale [IsAlgClosed k]
    {B : Type u} [CommRing B] [Nontrivial B] [Algebra k B] [PreconnectedSpace (PrimeSpectrum B)]
    (j : Q →ₐc[k] H)
    (hEtale : Algebra.Etale k (H ⧸ hopfKernelIdeal j))
    (p : H →ₐ[k] B) (hp : hopfPointPrecompose j p = hopfPointOne) :
    ∃ a : H →ₐ[k] k, hopfPointPrecompose j a = hopfPointOne ∧
      p = (Algebra.ofId k B).comp a := by
  let J := hopfKernelIdeal j
  have hJ : J ≤ RingHom.ker p.toRingHom := by
    change (RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom).map
      (j : Q →ₐ[k] H).toRingHom ≤ RingHom.ker p.toRingHom
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change (Bialgebra.counitAlgHom k Q) x = 0 at hx
    change p (j x) = 0
    have h := DFunLike.congr_fun hp x
    change p (j x) = algebraMap k B ((Bialgebra.counitAlgHom k Q) x) at h
    rw [hx, map_zero] at h
    exact h
  let v := Ideal.Quotient.liftₐ J p hJ
  let r := Ideal.Quotient.mkₐ k J
  letI : Algebra.Etale k (H ⧸ J) := hEtale
  obtain ⟨c, hc⟩ := algHom_eq_constant_of_etale_and_preconnected v
  refine ⟨c.comp r, ?_, ?_⟩
  · exact (congrArg (fun q => c.comp q) (hopfKernel_mk_precompose j)).trans (hopfPointOne_postcompose c)
  · exact (AlgHom.ext fun _ => rfl : p = v.comp r).trans
      ((congrArg (fun f => f.comp r) hc).trans (AlgHom.comp_assoc _ _ _))

/-- On a connected affine base, a regular multiplier with identity image
under an étale quotient is a single constant kernel point. -/
theorem exists_constant_coverKernelPoint [IsAlgClosed k]
    {B : Type u} [CommRing B] [Nontrivial B] [Algebra k B] [PreconnectedSpace (PrimeSpectrum B)]
    (j : Q →ₐc[k] H)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra; Algebra.Etale Q H)
    (p : H →ₐ[k] B) (hp : hopfPointPrecompose j p = hopfPointOne) :
    ∃ a : H →ₐ[k] k, hopfPointPrecompose j a = hopfPointOne ∧
      p = (Algebra.ofId k B).comp a :=
  exists_constant_coverKernelPoint_of_kernelEtale j (coverKernel_etale_of_etale j hEtale) p hp

end EValuesFactorization
