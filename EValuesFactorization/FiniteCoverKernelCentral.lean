import EValuesFactorization.CentralCoverKernel
import EValuesFactorization.FiniteAbelianHopfModel
import Mathlib.RingTheory.TensorProduct.Finite

/-! The kernel of a finite group cover in characteristic zero is finite étale,
and its constant points act centrally on the connected covering group. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing H] [HopfAlgebra k H]

/-- A finite group morphism has a finite kernel coordinate algebra. -/
theorem coverKernel_finite_of_finite (j : Q →ₐc[k] H)
    (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite) :
    Module.Finite k (H ⧸ hopfKernelIdeal j) := by
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : Algebra Q k := (Bialgebra.counitAlgHom k Q).toRingHom.toAlgebra
  letI : Module.Finite Q H := hFinite
  let e := (coverKernelBaseChangeEquiv j).symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- Over an algebraically closed characteristic-zero field, the kernel of a
finite group morphism is split étale. -/
theorem coverKernel_etale_of_finite (j : Q →ₐc[k] H)
    (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite) :
    Algebra.Etale k (H ⧸ hopfKernelIdeal j) := by
  letI := (hopfKernelIdeal_isHopf j).quotientHopf
  letI := coverKernel_finite_of_finite j hFinite
  exact finiteHopfEtale k (H ⧸ hopfKernelIdeal j)

/-- Every constant point of the finite kernel commutes with every point of the
connected cover, over every coefficient algebra. -/
theorem constantCoverKernelPoint_commutes_of_finite [IsDomain H]
    (j : Q →ₐc[k] H) (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite)
    (a : H →ₐ[k] k) (ha : hopfPointPrecompose j a = hopfPointOne)
    {B : Type u} [CommRing B] [Algebra k B] (p : H →ₐ[k] B) :
    hopfPointMul p ((Algebra.ofId k B).comp a) =
      hopfPointMul ((Algebra.ofId k B).comp a) p := by
  let V := H ⊗[k] k
  let e : V ≃ₐ[k] H := Algebra.TensorProduct.rid k k H
  letI : IsDomain V := MulEquiv.isDomain _ e.toMulEquiv
  letI : IrreducibleSpace (PrimeSpectrum V) := PrimeSpectrum.irreducibleSpace (R := V)
  letI : PreconnectedSpace (PrimeSpectrum V) := PreirreducibleSpace.preconnectedSpace (PrimeSpectrum V)
  letI : Group (H →ₐ[k] V) := hopfPointGroup
  letI : Group (Q →ₐ[k] V) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let x : H →ₐ[k] V := Algebra.TensorProduct.includeLeft
  let c := (Algebra.ofId k V).comp a
  let r := hopfPointPrecompose (A := V) j
  have hr : r c = 1 := by
    change (Algebra.ofId k V).comp (hopfPointPrecompose (A := k) j a) = hopfPointOne
    rw [ha, hopfPointOne_postcompose]
  have hConj : r (x * c * x⁻¹) = 1 := by
    rw [map_mul r, map_mul r, map_inv r, hr, mul_one, mul_inv_cancel]
  obtain ⟨b, _, hb⟩ :=
    exists_constant_coverKernelPoint_of_kernelEtale (B := V) j (coverKernel_etale_of_finite j hFinite)
      (x * c * x⁻¹) hConj
  let ε := (Bialgebra.counitAlgHom k H).comp e.toAlgHom
  let f : (H →ₐ[k] V) →* (H →ₐ[k] k) := {
    toFun := ε.comp
    map_one' := hopfPointOne_postcompose (H := H) ε
    map_mul' := fun x y => hopfPointMul_postcompose ε x y }
  have hfx : f x = 1 := by
    apply AlgHom.ext
    intro z
    change (Bialgebra.counitAlgHom k H) (e (z ⊗ₜ[k] (1 : k))) = _
    rw [Algebra.TensorProduct.rid_tmul, one_smul]
    rfl
  have hfConst (z : H →ₐ[k] k) : f ((Algebra.ofId k V).comp z) = z := by
    apply AlgHom.ext
    intro h
    exact ε.commutes (z h)
  have hab : a = b := by
    have h := congrArg f hb
    have hfa : f c = a := hfConst a
    rw [map_mul f, map_mul f, map_inv f, hfx, hfa, hfConst b, one_mul, inv_one, mul_one] at h
    exact h
  have hcomm : x * c = c * x := by
    have h := congrArg (· * x) hb
    change x * c * x⁻¹ * x = (Algebra.ofId k V).comp b * x at h
    rw [← hab, show (Algebra.ofId k V).comp a = c from rfl, mul_assoc (x * c),
      inv_mul_cancel, mul_one] at h
    exact h
  let q := p.comp e.toAlgHom
  have h := congrArg q.comp hcomm
  change q.comp (hopfPointMul x c) = q.comp (hopfPointMul c x) at h
  rw [hopfPointMul_postcompose, hopfPointMul_postcompose] at h
  have hx : q.comp x = p := by
    apply AlgHom.ext
    intro z
    change p (e (z ⊗ₜ[k] (1 : k))) = p z
    rw [Algebra.TensorProduct.rid_tmul, one_smul]
  have hc : q.comp c = (Algebra.ofId k B).comp a := by
    apply AlgHom.ext
    intro z
    exact q.commutes (a z)
  simpa only [hx, hc] using h

/-- The literal kernel of a connected finite cover is a product of split
finite cyclic group schemes. -/
theorem exists_muProductCoordinateAlgebra_equiv_of_finiteCover [IsDomain H]
    (j : Q →ₐc[k] H) (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite) :
    let hI := hopfKernelIdeal_isHopf j
    let V := H ⧸ hopfKernelIdeal j
    letI : HopfAlgebra k V := hI.quotientHopf
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ (∏ i, n i) = Module.finrank k V ∧
      Nonempty (V ≃ₐc[k] MuProductCoordinateAlgebra k n) := by
  intro hI V
  letI : HopfAlgebra k V := hI.quotientHopf
  letI : Module.Finite k V := coverKernel_finite_of_finite j hFinite
  apply exists_muProductCoordinateAlgebra_equiv_of_abelianPoints
  intro a b
  let π := hI.quotientBialgHom
  letI : Group (V →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let f := hopfPointPrecompose (A := k) π
  have hInjective : Function.Injective f := by
    intro p q hpq
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j) x
    exact AlgHom.congr_fun hpq y
  have hb : hopfPointPrecompose j (f b) = hopfPointOne := by
    change (b.comp (Ideal.Quotient.mkₐ k (hopfKernelIdeal j))).comp (j : Q →ₐ[k] H) = _
    rw [AlgHom.comp_assoc, show (Ideal.Quotient.mkₐ k (hopfKernelIdeal j)).comp (j : Q →ₐ[k] H) =
      hopfPointOne from hopfKernel_mk_precompose j, hopfPointOne_postcompose]
  have hc := constantCoverKernelPoint_commutes_of_finite j hFinite (f b) hb (f a)
  have hId : Algebra.ofId k k = AlgHom.id k k := AlgHom.ext fun _ => rfl
  rw [hId, AlgHom.id_comp] at hc
  apply hInjective
  change f (a * b) = f (b * a)
  rw [map_mul f, map_mul f]
  exact hc

end EValuesFactorization
