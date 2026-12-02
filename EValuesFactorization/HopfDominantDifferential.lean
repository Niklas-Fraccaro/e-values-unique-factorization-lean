import EValuesFactorization.FlatDualNumberLift
import WideE.AdjointCentralizerTangent
import WideE.AffineGroupQuotient
import WideE.GaloisKernelReduction
import WideE.HopfCartier
import WideE.HopfLieMap
import Mathlib.RingTheory.TensorProduct.Quotient

/-! A dominant affine group map lifts every identity tangent vector in characteristic zero. -/

namespace EValuesFactorization

noncomputable section

open Function TrivSqZeroExt WideE
open scoped DualNumber TensorProduct

universe u

section Tensor

variable {k Q A B : Type u} [CommRing k] [CommRing Q] [CommRing A] [CommRing B]
  [Algebra k Q] [Algebra k A] [Algebra k B] [Algebra Q A] [Algebra Q B]
  [IsScalarTower k Q A] [IsScalarTower k Q B]

omit [Algebra k B] [IsScalarTower k Q B] in
private theorem scalarTensor_tower (x : k) :
    algebraMap k (A ⊗[Q] B) x =
      algebraMap Q (A ⊗[Q] B) (algebraMap k Q x) := by
  change algebraMap k A x ⊗ₜ[Q] (1 : B) =
    algebraMap Q A (algebraMap k Q x) ⊗ₜ[Q] (1 : B)
  rw [← IsScalarTower.algebraMap_apply k Q A]

private def rightTensorAlgHom : B →ₐ[k] A ⊗[Q] B where
  toRingHom := (Algebra.TensorProduct.includeRight : B →ₐ[Q] A ⊗[Q] B).toRingHom
  commutes' x := by
    rw [scalarTensor_tower (Q := Q), IsScalarTower.algebraMap_apply k Q B]
    exact (Algebra.TensorProduct.includeRight : B →ₐ[Q] A ⊗[Q] B).commutes (algebraMap k Q x)

end Tensor

private theorem tensorScalar_balance {Q A B : Type u} [CommRing Q] [CommRing A] [CommRing B]
    [Algebra Q A] [Algebra Q B] (x : Q) :
    (1 : A) ⊗ₜ[Q] algebraMap Q B x = algebraMap Q A x ⊗ₜ[Q] (1 : B) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (TensorProduct.smul_tmul (R := Q) x (1 : A) (1 : B)).symm

section Dominance

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsDomain H]

set_option maxHeartbeats 1300000 in
/-- An injective map of Hopf coordinate algebras lifts all dual-number points
at the identity. -/
theorem exists_identityInfinitesimal_lift_of_injective (j : Q →ₐc[k] H) (hj : Injective j)
    (p : HopfInfinitesimalPoint k Q k) :
    ∃ a : HopfInfinitesimalPoint k H k, a.val.comp (j : Q →ₐ[k] H) = p.val := by
  let c := Bialgebra.counitAlgHom k Q
  let f : Q →ₐ[k] H := j
  letI : Algebra Q H := f.toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom f
  letI : Algebra Q k := c.toRingHom.toAlgebra
  letI : IsScalarTower k Q k := IsScalarTower.of_algHom c
  letI : Algebra Q (DualNumber k) := p.val.toRingHom.toAlgebra
  letI : Module Q (DualNumber k) := Algebra.toModule
  letI : SMul k (DualNumber k) := (inferInstance : Algebra k (DualNumber k)).toSMul
  letI : SMul Q (DualNumber k) := (inferInstance : Algebra Q (DualNumber k)).toSMul
  letI : IsScalarTower k Q (DualNumber k) := IsScalarTower.of_algHom p.val
  letI : IsScalarTower Q Q (DualNumber k) := IsScalarTower.of_algebraMap_eq fun q => by simp
  letI : Module.FaithfullyFlat Q H := affineGroupQuotient_faithfullyFlat j hj
  let P := DualNumber k ⊗[Q] H
  let K := H ⧸ hopfKernelIdeal j
  let I := RingHom.ker c.toRingHom
  let mk := Ideal.Quotient.mkₐ k (hopfKernelIdeal j)
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : Algebra.FiniteType k K := Algebra.FiniteType.of_surjective inferInstance mk
    (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j))
  letI : Algebra.Smooth k K := hopfSmooth_of_charZero k K
  letI : CommRing P := Algebra.TensorProduct.instCommRing (R := Q) (A := DualNumber k) (B := H)
  letI : Algebra k P := Algebra.TensorProduct.leftAlgebra (R := Q) (S := k) (A := DualNumber k) (B := H)
  letI : Algebra (DualNumber k) P :=
    Algebra.TensorProduct.leftAlgebra (R := Q) (S := DualNumber k) (A := DualNumber k) (B := H)
  letI : Module.Flat (DualNumber k) P := Module.Flat.baseChange Q (DualNumber k) H
  let red : DualNumber k →ₐ[Q] k :=
    { toRingHom := (TrivSqZeroExt.fstHom k k k : DualNumber k →ₐ[k] k).toRingHom
      commutes' := fun q => p.property q }
  have hred : Surjective red := fun a => ⟨inl a, rfl⟩
  have hredKer : RingHom.ker red = Ideal.span {(ε : DualNumber k)} := by
    ext a
    change a.fst = 0 ↔ _
    rw [Ideal.mem_span_singleton]
    constructor
    · intro ha
      refine ⟨inl a.snd, ?_⟩
      symm
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, ha]
      · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
          TrivSqZeroExt.fst_inl, zero_mul, one_mul, zero_add]
    · rintro ⟨b, rfl⟩
      rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
  let cQ := Algebra.ofId Q k
  have hc : Surjective cQ := fun x => ⟨algebraMap k Q x, c.commutes x⟩
  let cEquiv : (Q ⧸ I) ≃ₐ[Q] k := Ideal.quotientKerAlgEquivOfSurjective (f := cQ) hc
  let fiber : (k ⊗[Q] H) ≃ₐ[Q] K :=
    (Algebra.TensorProduct.comm Q k H).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[Q] H) cEquiv.symm).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot H I).symm.restrictScalars Q))
  have hfiber (x : H) : fiber (1 ⊗ₜ[Q] x) = mk x := by
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot H I).symm
      (x ⊗ₜ[Q] cEquiv.symm 1) = mk x
    rw [map_one]
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot H I).injective
    rw [AlgEquiv.apply_symm_apply]
    exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk H I x).symm
  let collapse := Algebra.TensorProduct.map red (AlgHom.id Q H)
  let πQ : P →ₐ[Q] K := fiber.toAlgHom.comp collapse
  let π : P →ₐ[k] K :=
    { toRingHom := πQ.toRingHom
      commutes' := fun x => by
        change πQ (algebraMap k P x) = _
        rw [scalarTensor_tower (Q := Q), πQ.commutes, ← IsScalarTower.algebraMap_apply k Q K] }
  have hCollapse : Surjective collapse := by
    change Surjective (TensorProduct.map red.toLinearMap (LinearMap.id : H →ₗ[Q] H))
    exact TensorProduct.map_surjective hred Function.surjective_id
  have hπ : Surjective π := fiber.surjective.comp hCollapse
  have hKer : RingHom.ker π = Ideal.span {algebraMap (DualNumber k) P (ε : DualNumber k)} := by
    have h : RingHom.ker π = RingHom.ker collapse := by
      ext x
      change fiber (collapse x) = 0 ↔ collapse x = 0
      constructor
      · intro hx
        exact fiber.injective (hx.trans (map_zero fiber).symm)
      · intro hx
        rw [hx, map_zero]
    rw [h, Algebra.TensorProduct.rTensor_ker red hred, hredKer, Ideal.map_span, Set.image_singleton]
    rfl
  let l : DualNumber k →ₐ[k] P := Algebra.TensorProduct.includeLeft
  let r : H →ₐ[k] P := rightTensorAlgHom
  let χ := Bialgebra.counitAlgHom k K
  obtain ⟨y, hy, hyε⟩ := exists_dualNumber_point_lift π hπ hKer χ
  have hl : y.comp l = AlgHom.id k (DualNumber k) := DualNumber.algHom_ext hyε
  have hπr (x : H) : π (r x) = mk x := by
    change fiber (collapse ((1 : DualNumber k) ⊗ₜ[Q] x)) = mk x
    rw [Algebra.TensorProduct.map_tmul, map_one]
    exact hfiber x
  have hχ : χ.comp mk = Bialgebra.counitAlgHom k H :=
    BialgHomClass.counitAlgHom_comp (hopfKernelIdeal_isHopf j).quotientBialgHom
  refine ⟨⟨y.comp r, fun x => ?_⟩, ?_⟩
  · change (y (r x)).fst = _
    rw [hy, hπr]
    exact DFunLike.congr_fun hχ x
  · apply AlgHom.ext
    intro x
    have hrx : r (f x) = l (p.val x) := by
      change (1 : DualNumber k) ⊗ₜ[Q] algebraMap Q H x = algebraMap Q (DualNumber k) x ⊗ₜ[Q] (1 : H)
      exact tensorScalar_balance x
    change y (r (f x)) = p.val x
    rw [hrx]
    exact DFunLike.congr_fun hl (p.val x)

/-- Every dominant map from an integral finite-type affine group in
characteristic zero has surjective differential at the identity. -/
theorem hopfLiePullback_surjective_of_injective (j : Q →ₐc[k] H) (hj : Injective j) :
    Surjective (hopfLiePullback (A := k) (j : Q →ₐ[k] H) (BialgHomClass.counitAlgHom_comp j)) := by
  intro x
  let eQ := hopfInfinitesimalPointEquiv k Q k
  let eH := hopfInfinitesimalPointEquiv k H k
  obtain ⟨a, ha⟩ := exists_identityInfinitesimal_lift_of_injective j hj (eQ x)
  refine ⟨eH.symm a, eQ.injective (Subtype.ext ?_)⟩
  change hopfLieInfinitesimalPoint
    (hopfLiePullback (j : Q →ₐ[k] H) (BialgHomClass.counitAlgHom_comp j) (eH.symm a)) = (eQ x).val
  rw [hopfLieInfinitesimalPoint_pullback,
    ← hopfInfinitesimalPointEquiv_val, eH.apply_symm_apply]
  exact ha

set_option maxHeartbeats 650000 in
/-- The induced Lie morphism of invariant derivations is surjective. -/
theorem hopfInvariantDerivationsMap_surjective_of_injective (j : Q →ₐc[k] H) (hj : Injective j) :
    Surjective (hopfInvariantDerivationsMap j) := by
  let eQ := hopfLieVectorInvariantDerivations (k := k) (H := Q)
  let eH := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let h := BialgHomClass.counitAlgHom_comp j
  intro D
  obtain ⟨x, hx⟩ := hopfLiePullback_surjective_of_injective j hj (eQ.symm D)
  refine ⟨eH x, eQ.symm.injective ?_⟩
  apply LinearMap.ext
  intro q
  obtain ⟨a, rfl⟩ := hopfCotangentProjection_surjective k Q q
  calc
    _ = Bialgebra.counitAlgHom k Q ((hopfInvariantDerivationsMap j (eH x)).val a) := by
      rw [← hopfLieVectorInvariantDerivations_counit, eQ.apply_symm_apply]
    _ = Bialgebra.counitAlgHom k H ((eH x).val (j a)) := hopfInvariantDerivationsMap_counit j _ _
    _ = x (hopfCotangentProjection k H (j a)) := hopfLieVectorInvariantDerivations_counit _ _
    _ = hopfLiePullback (j : Q →ₐ[k] H) h x (hopfCotangentProjection k Q a) :=
      (hopfLiePullback_projection (j : Q →ₐ[k] H) h x a).symm
    _ = _ := congrArg (fun y : HopfLieVector k Q k => y (hopfCotangentProjection k Q a)) hx

end Dominance

end

end EValuesFactorization
