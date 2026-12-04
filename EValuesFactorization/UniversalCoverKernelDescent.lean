import EValuesFactorization.FiniteCoverKernelCentral
import EValuesFactorization.FiniteKernelLiftUniqueness
import WideE.AffineGroupQuotient
import WideE.HopfKernelTorsor
import WideE.HopfRestriction
import WideE.TorsorWeightDescent

/-! Comparison and descent of coordinate maps across a kernel quotient. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k A B C D : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D]

variable [CharZero k] [IsAlgClosed k] [IsDomain D] in
/-- The lift chosen on the connected upper cover agrees with the realized
map pulled back from the upper semisimple group. In particular it kills
the upper kernel, and an injective chosen lift certifies an embedding
already in the upper semisimple group. -/
theorem finiteCover_projection_eq_of_common_quotient
    (j : A →ₐc[k] B) (hFinite : (j : A →ₐ[k] B).toRingHom.Finite)
    (q : C →ₐc[k] D) (u : A →ₐc[k] C)
    (p : B →ₐc[k] D) (r : B →ₐc[k] C)
    (hp : p.comp j = q.comp u) (hr : r.comp j = u) :
    p = q.comp r ∧ (Injective p → Injective r) ∧
      ∀ x : B, Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (p x) =
        algebraMap k (D ⧸ hopfKernelIdeal q) (Bialgebra.counitAlgHom k B x) := by
  letI : Module.Finite k (B ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j hFinite
  have he : p = q.comp r := by
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel j
    rw [hp, BialgHom.comp_assoc, hr]
  refine ⟨he, fun hi x y hxy => hi ?_, ?_⟩
  · rw [he]
    exact congrArg q hxy
  · intro x
    rw [he]
    change Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (q (r x)) = _
    have h := AlgHom.congr_fun (hopfKernel_mk_precompose q) (r x)
    change Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (q (r x)) =
      algebraMap k (D ⧸ hopfKernelIdeal q) (Bialgebra.counitAlgHom k C (r x)) at h
    rw [show Bialgebra.counitAlgHom k C (r x) = Bialgebra.counitAlgHom k B x
      from AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp r) x] at h
    exact h

set_option maxHeartbeats 1300000 in
/-- A Hopf map that is trivial on the scheme-theoretic kernel of a
faithfully flat Hopf quotient descends uniquely across that quotient. -/
theorem exists_hopfFactor_of_quotientKernel
    [Algebra.FiniteType k B] [Algebra.FiniteType k D]
    (q : C →ₐc[k] D) (hq : Injective q)
    (hFlat : letI : Algebra C D := (q : C →ₐ[k] D).toRingHom.toAlgebra
      Module.FaithfullyFlat C D)
    (p : B →ₐc[k] D)
    (hKill : ∀ x : B, Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (p x) =
      algebraMap k (D ⧸ hopfKernelIdeal q) (Bialgebra.counitAlgHom k B x)) :
    ∃ r : B →ₐc[k] C, q.comp r = p ∧ (Injective p → Injective r) ∧
      ∀ r' : B →ₐc[k] C, q.comp r' = p → r' = r := by
  let q₁ : C →ₐ[k] D := q
  let p₁ : B →ₐ[k] D := p
  letI : Algebra C D := q₁.toRingHom.toAlgebra
  letI : IsScalarTower k C D := IsScalarTower.of_algHom q₁
  let V := D ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf q).quotientHopf
  let π := Ideal.Quotient.mkₐ k (hopfKernelIdeal q)
  let T := regularKernelTorsor q hFlat
  have hTensor : Algebra.TensorProduct.map p₁ (π.comp p₁) =
      (Algebra.TensorProduct.includeLeft : D →ₐ[k] D ⊗[k] V).comp
        (p₁.comp (coactionCounit : B ⊗[k] B →ₐ[k] B)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.comp_apply]
    change p a ⊗ₜ[k] π (p b) =
      p₁ (a * algebraMap k B (Bialgebra.counitAlgHom k B b)) ⊗ₜ[k] (1 : V)
    rw [hKill b, map_mul, p₁.commutes, mul_comm (p₁ a)]
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (Bialgebra.counitAlgHom k B b) (p₁ a) (1 : V)).symm
  have hFixed (x : B) : T.coaction (p x) = p x ⊗ₜ[k] (1 : V) := by
    change (Algebra.TensorProduct.map (AlgHom.id k D) π)
        (Bialgebra.comulAlgHom k D (p x)) = _
    have hComul : (Algebra.TensorProduct.map p₁ p₁) (Bialgebra.comulAlgHom k B x) =
        Bialgebra.comulAlgHom k D (p x) := CoalgHomClass.map_comp_comul_apply (R := k) p x
    rw [← hComul]
    change ((Algebra.TensorProduct.map (AlgHom.id k D) π).comp
      (Algebra.TensorProduct.map p₁ p₁)) (Bialgebra.comulAlgHom k B x) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hTensor,
      AlgHom.comp_apply, AlgHom.comp_apply]
    rw [show coactionCounit (Bialgebra.comulAlgHom k B x) = x
      from (regularAffineHopfTorsor k B).counital x]
    rfl
  have hRange (x : B) : p₁ x ∈ q₁.range := T.exists_baseScalar_of_invariant _ (hFixed x)
  let e := AlgEquiv.ofInjective q₁ hq
  let r := e.symm.toAlgHom.comp (p₁.codRestrict q₁.range hRange)
  have hFactor (x : B) : q₁ (r x) = p₁ x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨p₁ x, hRange x⟩)
  have hFactorHom : q₁.comp r = p₁ := AlgHom.ext hFactor
  have hε : (Bialgebra.counitAlgHom k C).comp r = Bialgebra.counitAlgHom k B := by
    rw [← BialgHomClass.counitAlgHom_comp q, AlgHom.comp_assoc, hFactorHom,
      BialgHomClass.counitAlgHom_comp p]
  have hΔ : (Algebra.TensorProduct.map r r).comp (Bialgebra.comulAlgHom k B) =
      (Bialgebra.comulAlgHom k C).comp r := by
    let M := Algebra.TensorProduct.map q₁ q₁
    apply AlgHom.ext
    intro x
    apply tensorAlgHom_injective q₁ q₁ hq hq
    calc
      M ((Algebra.TensorProduct.map r r) (Bialgebra.comulAlgHom k B x)) =
          (Algebra.TensorProduct.map p₁ p₁) (Bialgebra.comulAlgHom k B x) := by
        change (M.comp (Algebra.TensorProduct.map r r)) (Bialgebra.comulAlgHom k B x) = _
        rw [← Algebra.TensorProduct.map_comp, hFactorHom]
      _ = Bialgebra.comulAlgHom k D (p x) := CoalgHomClass.map_comp_comul_apply (R := k) p x
      _ = Bialgebra.comulAlgHom k D (q (r x)) :=
        congrArg (Bialgebra.comulAlgHom k D) (hFactor x).symm
      _ = M (Bialgebra.comulAlgHom k C (r x)) :=
        (CoalgHomClass.map_comp_comul_apply (R := k) q (r x)).symm
  let f := BialgHom.ofAlgHom r (LinearMap.ext fun x => AlgHom.congr_fun hε x)
    (LinearMap.ext fun x => AlgHom.congr_fun hΔ x)
  have hf : q.comp f = p := BialgHom.coe_algHom_injective hFactorHom
  refine ⟨f, hf, fun hp x y h => hp ?_, fun f' hf' => BialgHom.ext fun x => hq ?_⟩
  · exact (hFactor x).symm.trans ((congrArg q₁ h).trans (hFactor y))
  · exact (DFunLike.congr_fun hf' x).trans (hFactor x).symm

/-- In the integral case the actual injective group quotient has the
faithfully flat scalar structure needed for the kernel descent. -/
theorem exists_hopfFactor_of_integralQuotientKernel
    [IsAlgClosed k] [IsDomain D]
    [Algebra.FiniteType k B] [Algebra.FiniteType k C] [Algebra.FiniteType k D]
    (q : C →ₐc[k] D) (hq : Injective q) (p : B →ₐc[k] D)
    (hKill : ∀ x : B, Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (p x) =
      algebraMap k (D ⧸ hopfKernelIdeal q) (Bialgebra.counitAlgHom k B x)) :
    ∃ r : B →ₐc[k] C, q.comp r = p ∧ (Injective p → Injective r) ∧
      ∀ r' : B →ₐc[k] C, q.comp r' = p → r' = r :=
  exists_hopfFactor_of_quotientKernel q hq (affineGroupQuotient_faithfullyFlat q hq) p hKill

end

end EValuesFactorization
