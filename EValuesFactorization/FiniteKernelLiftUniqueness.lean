import WideE.GaloisKernelReduction
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Two pointed maps from an integral affine scheme into an algebraic group
agree when they agree after quotienting by a finite kernel. -/

namespace EValuesFactorization

noncomputable section

open WideE

variable {k C A : Type*} [Field k] [IsAlgClosed k]
  [CommRing C] [Algebra k C] [Algebra.IsIntegral k C] [CommRing A] [IsDomain A] [Algebra k A]

/-- An algebra-valued point of an integral algebra has scalar values when the
target is a domain and the base field is algebraically closed. -/
theorem exists_scalar_of_integralAlgebraHom (f : C →ₐ[k] A) (x : C) :
    ∃ c : k, algebraMap k A c = f x := by
  letI : Algebra.IsIntegral k f.range := ⟨fun y => by
    obtain ⟨z, rfl⟩ := f.rangeRestrict_surjective y
    exact IsIntegral.map f.rangeRestrict (Algebra.IsIntegral.isIntegral z)⟩
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := f.range)).surjective (f.rangeRestrict x)
  exact ⟨c, congrArg Subtype.val hc⟩

variable {Q H : Type*} [CommRing Q] [CommRing H] [HopfAlgebra k Q] [HopfAlgebra k H]

/-- A pair of maps with equal composition into the quotient and equal value at
a base point must coincide. The ratio takes values in the finite identity fiber. -/
theorem pointed_maps_eq_of_agree_mod_finiteHopfKernel
    (j : Q →ₐc[k] H) [Module.Finite k (H ⧸ hopfKernelIdeal j)]
    (e : A →ₐ[k] k) (f g : H →ₐ[k] A) (he : e.comp f = e.comp g)
    (h : f.comp (j : Q →ₐ[k] H) = g.comp (j : Q →ₐ[k] H)) : f = g := by
  letI := hopfPointGroup (k := k) (H := H) (A := A)
  letI := hopfPointGroup (k := k) (H := Q) (A := A)
  letI := hopfPointGroup (k := k) (H := H) (A := k)
  let b : H →ₐ[k] A := f * g⁻¹
  let q := hopfPointPrecompose (A := A) j
  have hb : q b = 1 := by
    have hq : q f = q g := h
    change q (f * g⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  have hk : hopfKernelIdeal j ≤ RingHom.ker b.toRingHom := by
    rw [hopfKernelIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    change (Bialgebra.counitAlgHom k Q) x = 0 at hx
    have hh := DFunLike.congr_fun hb x
    change b (j x) = algebraMap k A ((Bialgebra.counitAlgHom k Q) x) at hh
    change b (j x) = 0
    rw [hh, hx, map_zero]
  let b' := Ideal.Quotient.liftₐ (hopfKernelIdeal j) b hk
  let e' : (H →ₐ[k] A) →* (H →ₐ[k] k) :=
    { toFun := fun u => e.comp u
      map_one' := hopfPointOne_postcompose e
      map_mul' := hopfPointMul_postcompose e }
  have heb : e' b = 1 := by
    have he' : e' f = e' g := he
    change e' (f * g⁻¹) = 1
    rw [map_mul, map_inv, he', mul_inv_cancel]
  have hb1 : b = 1 := by
    apply AlgHom.ext
    intro x
    obtain ⟨c, hc⟩ := exists_scalar_of_integralAlgebraHom b' (Ideal.Quotient.mk (hopfKernelIdeal j) x)
    change algebraMap k A c = b x at hc
    have hx := DFunLike.congr_fun heb x
    change e (b x) = (Bialgebra.counitAlgHom k H) x at hx
    rw [← hc, e.commutes] at hx
    change c = (Bialgebra.counitAlgHom k H) x at hx
    change b x = algebraMap k A ((Bialgebra.counitAlgHom k H) x)
    rw [← hx, hc]
  exact mul_inv_eq_one.mp hb1

/-- Hopf morphisms from an integral source group that agree in a finite-kernel
quotient agree before taking the quotient. -/
theorem bialgHom_eq_of_comp_eq_of_finiteHopfKernel
    {D : Type*} [CommRing D] [IsDomain D] [HopfAlgebra k D]
    (j : Q →ₐc[k] H) [Module.Finite k (H ⧸ hopfKernelIdeal j)]
    (f g : H →ₐc[k] D) (h : f.comp j = g.comp j) : f = g := by
  have he : (Bialgebra.counitAlgHom k D).comp (f : H →ₐ[k] D) =
      (Bialgebra.counitAlgHom k D).comp (g : H →ₐ[k] D) :=
    (BialgHomClass.counitAlgHom_comp f).trans (BialgHomClass.counitAlgHom_comp g).symm
  have hf : (f : H →ₐ[k] D) = (g : H →ₐ[k] D) :=
    pointed_maps_eq_of_agree_mod_finiteHopfKernel j (Bialgebra.counitAlgHom k D) f g he
      (congrArg (fun u : Q →ₐc[k] D => (u : Q →ₐ[k] D)) h)
  exact DFunLike.ext f g fun x =>
    congrArg (fun u : H →ₐ[k] D => u x) hf

end

end EValuesFactorization
