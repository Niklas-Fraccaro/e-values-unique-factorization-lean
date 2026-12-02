import EValuesFactorization.CompatiblePoints
import EValuesFactorization.HopfKernelMap

/-! Points of a quotient square lift simultaneously after correction by the actual kernel. -/

namespace EValuesFactorization

noncomputable section

open WideE

universe u

section Lift

variable {k C D : Type*} [Field k] [IsAlgClosed k]
  [CommRing C] [Algebra k C] [CommRing D] [Algebra k D] [Algebra.FiniteType k D]

theorem exists_kPoint_lift_of_algHom_faithfullyFlat (f : C →ₐ[k] D)
    (hFlat : letI : Algebra C D := f.toRingHom.toAlgebra; Module.FaithfullyFlat C D)
    (p : C →ₐ[k] k) : ∃ q : D →ₐ[k] k, q.comp f = p := by
  letI : Algebra C D := f.toRingHom.toAlgebra
  letI : IsScalarTower k C D := IsScalarTower.of_algHom f
  letI : Module.FaithfullyFlat C D := hFlat
  exact exists_kPoint_lift_of_faithfullyFlat (R := C) (S := D) p

end Lift

section Correction

variable {k Q A S B : Type u} [Field k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [HopfAlgebra k S] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

set_option maxHeartbeats 650000 in
/-- If points lift along the upper quotient and along the transition of
kernels, every compatible pair of points lifts simultaneously. -/
theorem exists_kPoint_lift_of_quotient_square
    (j : Q →ₐc[k] A) (j' : S →ₐc[k] B) (i : A →ₐc[k] B) (r : Q →ₐc[k] S)
    (hSquare : i.comp j = j'.comp r)
    (hFlat : letI : Algebra S B := (j' : S →ₐ[k] B).toRingHom.toAlgebra; Module.FaithfullyFlat S B)
    (hLiftKernel :
      let K := A ⧸ hopfKernelIdeal j
      let L := B ⧸ hopfKernelIdeal j'
      letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
      letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
      Function.Surjective fun p : L →ₐ[k] k => p.comp (hopfKernelMap j j' i r hSquare : K →ₐ[k] L))
    (p : A →ₐ[k] k) (s : S →ₐ[k] k) (hps : p.comp (j : Q →ₐ[k] A) = s.comp (r : Q →ₐ[k] S)) :
    ∃ b : B →ₐ[k] k, b.comp (i : A →ₐ[k] B) = p ∧ b.comp (j' : S →ₐ[k] B) = s := by
  obtain ⟨b, hb⟩ := exists_kPoint_lift_of_algHom_faithfullyFlat (j' : S →ₐ[k] B) hFlat s
  letI : Group (Q →ₐ[k] k) := hopfPointGroup
  letI : Group (A →ₐ[k] k) := hopfPointGroup
  letI : Group (S →ₐ[k] k) := hopfPointGroup
  letI : Group (B →ₐ[k] k) := hopfPointGroup
  let q := hopfPointPrecompose (A := k) j
  let q' := hopfPointPrecompose (A := k) j'
  let a := hopfPointPrecompose (A := k) i
  have hCompat : q (a b) = q p := by
    apply AlgHom.ext
    intro x
    change b (i (j x)) = p (j x)
    have h := DFunLike.congr_fun hSquare x
    change i (j x) = j' (r x) at h
    rw [h]
    exact (DFunLike.congr_fun hb (r x)).trans (DFunLike.congr_fun hps x).symm
  let u := (a b)⁻¹ * p
  have hu : q u = 1 := by
    change q ((a b)⁻¹ * p) = 1
    rw [map_mul, map_inv, hCompat, inv_mul_cancel]
  let K := A ⧸ hopfKernelIdeal j
  let L := B ⧸ hopfKernelIdeal j'
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let π' := (hopfKernelIdeal_isHopf j').quotientBialgHom
  let F := hopfKernelMap j j' i r hSquare
  obtain ⟨v, hv⟩ := exists_hopfPoint_in_kernel_of_trivial_image j π
    Ideal.Quotient.mk_surjective Ideal.mk_ker u hu
  obtain ⟨v', hv'⟩ := hLiftKernel v
  let w := v'.comp (π' : B →ₐ[k] L)
  have hw : a w = u := by
    apply AlgHom.ext
    intro x
    change v' (π' (i x)) = u x
    calc
      _ = v' (F (π x)) := congrArg v' (hopfKernelMap_apply j j' i r hSquare x).symm
      _ = v (π x) := DFunLike.congr_fun hv' (π x)
      _ = _ := DFunLike.congr_fun hv x
  have hw' : q' w = 1 := by
    apply AlgHom.ext
    intro x
    change v' (π' (j' x)) = Bialgebra.counitAlgHom k S x
    have h := DFunLike.congr_fun (hopfKernel_mk_precompose j') x
    change π' (j' x) = algebraMap k L (Bialgebra.counitAlgHom k S x) at h
    rw [h, v'.commutes]
    rfl
  refine ⟨b * w, ?_, ?_⟩
  · change a (b * w) = p
    rw [map_mul, hw]
    change (a b) * ((a b)⁻¹ * p) = p
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · change q' (b * w) = s
    rw [map_mul, hw', mul_one]
    exact hb

end Correction

end

end EValuesFactorization
