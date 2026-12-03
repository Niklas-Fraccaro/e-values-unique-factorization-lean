import EValuesFactorization.CoverGroupCoordinates
import WideE.HopfKernelTorsor

/-! The kernel of the absolute group map acts on the exact affine cover. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

variable {k B R S J H : Type*} [Field k]
  [CommRing B] [CommRing R] [CommRing S] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k R] [Algebra k S] [Algebra B R] [Algebra B S]
  [IsScalarTower k B R] [IsScalarTower k B S] [HopfAlgebra k J] [HopfAlgebra k H]

local notation "M" => Algebra.TensorProduct.map

private theorem affineCover_coactionCounit_chart (T : AffineHopfTorsor k B R J)
    (z : R ⊗[B] R) : coactionCounit (T.chart.symm z) = Algebra.TensorProduct.lmul'' B z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [T.chart_symm_apply, map_mul, T.counital]
    change (a * algebraMap k R (Bialgebra.counitAlgHom k J 1)) * b = a * b
    rw [map_one, map_one, mul_one]

set_option maxHeartbeats 1300000 in
/-- The marked equivariant map exhibits the upper affine ring as a torsor
over the given lower ring under the actual scheme-theoretic kernel. Its
coaction is the restriction of the original absolute coaction. -/
theorem exists_affineCoverKernelTorsor (T : AffineHopfTorsor k B R J)
    (U : AffineHopfTorsor k B S H) (f : R →ₐ[B] S) (j : J →ₐc[k] H)
    (hEquiv : ∀ a, U.coaction (f a) = M (f.restrictScalars k) (j : J →ₐ[k] H) (T.coaction a))
    (hFlat : letI : Algebra R S := f.toRingHom.toAlgebra; Module.FaithfullyFlat R S) :
    let K := H ⧸ hopfKernelIdeal j
    letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
    letI : Algebra R S := f.toRingHom.toAlgebra
    letI : IsScalarTower k R S := IsScalarTower.of_algHom (f.restrictScalars k)
    ∃ V : AffineHopfTorsor k R S K, ∀ b,
      V.coaction b = M (AlgHom.id k S) (Ideal.Quotient.mkₐ k (hopfKernelIdeal j)) (U.coaction b) := by
  intro K
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algHom (f.restrictScalars k)
  letI : IsScalarTower B R S := IsScalarTower.of_algHom f
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let ε := Bialgebra.counitAlgHom k J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπj : (π : H →ₐ[k] K).comp (j : J →ₐ[k] H) = (Algebra.ofId k K).comp ε :=
    hopfKernel_mk_precompose j
  have hFactor : (M (AlgHom.id k S) (π : H →ₐ[k] K)).comp
        (M (f.restrictScalars k) (j : J →ₐ[k] H)) =
      (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] K).comp
        ((f.restrictScalars k).comp (coactionCounit : R ⊗[k] J →ₐ[k] R)) := by
    rw [← Algebra.TensorProduct.map_comp, hπj, AlgHom.id_comp]
    apply Algebra.TensorProduct.ext'
    intro a x
    rw [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.comp_apply]
    change f a ⊗ₜ[k] algebraMap k K (ε x) = f (a * algebraMap k R (ε x)) ⊗ₜ[k] (1 : K)
    rw [map_mul, show f (algebraMap k R (ε x)) = algebraMap k S (ε x) from
      (f.restrictScalars k).commutes (ε x), mul_comm (f a)]
    simpa only [Algebra.smul_def, mul_one] using (TensorProduct.smul_tmul (ε x) (f a) (1 : K)).symm
  have hfix (a : R) : U.kernelAction π (algebraMap R S a) = algebraMap R S a ⊗ₜ[k] (1 : K) := by
    change M (AlgHom.id k S) (π : H →ₐ[k] K) (U.coaction (f a)) = f a ⊗ₜ[k] (1 : K)
    rw [hEquiv, ← AlgHom.comp_apply, hFactor, AlgHom.comp_apply, AlgHom.comp_apply, T.counital]
    rfl
  refine ⟨⟨U.restrictCoactionOver π hfix, U.kernelAction_coassociative π,
    U.kernelAction_counital π, U.kernel_canonical_bijective_of_kills π hπ hfix ?_,
    hFlat, Algebra.FiniteType.of_surjective U.group_finiteType (π : H →ₐ[k] K) hπ⟩, fun _ => rfl⟩
  let r := kernelRelativeTensor (B := B) (Q := R) (S := S)
  let C := r.comp U.chart.toAlgHom
  change (Ideal.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom
      (RingHom.ker (π : H →ₐ[k] K).toRingHom)) ≤ RingHom.ker C.toRingHom
  rw [show RingHom.ker (π : H →ₐ[k] K).toRingHom = hopfKernelIdeal j from Ideal.mk_ker]
  change (((RingHom.ker ε.toRingHom).map (j : J →ₐ[k] H).toRingHom).map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom) ≤ _
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro x hx
  change r (U.chart ((1 : S) ⊗ₜ[k] j x)) = 0
  rw [← coverTorsorChart_natural T U f j hEquiv]
  have hDiag (z : R ⊗[B] R) :
      r (M f f z) = (1 : S) ⊗ₜ[R] f (Algebra.TensorProduct.lmul'' B z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add z w hz hw => simp only [map_add, hz, hw, TensorProduct.tmul_add]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, kernelRelativeTensor_tmul]
      change f a ⊗ₜ[R] f b = (1 : S) ⊗ₜ[R] f (a * b)
      rw [map_mul]
      simpa only [Algebra.smul_def, mul_one] using TensorProduct.smul_tmul a (1 : S) (f b)
  rw [hDiag, ← affineCover_coactionCounit_chart T, AlgEquiv.symm_apply_apply]
  change (1 : S) ⊗ₜ[R] f (1 * algebraMap k R (ε x)) = 0
  rw [show ε x = 0 from hx, map_zero, mul_zero, map_zero, TensorProduct.tmul_zero]

end EValuesFactorization
