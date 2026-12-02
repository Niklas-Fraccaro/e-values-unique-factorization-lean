import EValuesFactorization.HopfKernelMap
import WideE.HopfLieDerivation
import WideE.HopfLieMap

/-! The tangent Lie algebra of the actual identity fiber is the kernel of the quotient differential. -/

namespace EValuesFactorization

noncomputable section

open Function TrivSqZeroExt WideE

universe u

section Extensionality

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Invariant derivations are distinguished by evaluation at the identity. -/
theorem hopfInvariantDerivations_ext (D E : hopfInvariantDerivations k H)
    (h : ∀ a, Bialgebra.counitAlgHom k H (D.val a) = Bialgebra.counitAlgHom k H (E.val a)) :
    D = E := by
  let θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  apply θ.symm.injective
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := hopfCotangentProjection_surjective k H x
  rw [← hopfLieVectorInvariantDerivations_counit (θ.symm D) a, θ.apply_symm_apply,
    ← hopfLieVectorInvariantDerivations_counit (θ.symm E) a, θ.apply_symm_apply, h]

end Extensionality

section Kernel

variable {k Q H : Type u} [Field k] [CommRing Q] [HopfAlgebra k Q]
  [CommRing H] [HopfAlgebra k H]

set_option maxHeartbeats 850000 in
/-- The closed identity fiber gives the exact kernel of the quotient Lie map. -/
theorem hopfInvariantDerivationsMap_exact_kernel (j : Q →ₐc[k] H) :
    letI := (hopfKernelIdeal_isHopf j).quotientHopf
    Exact (hopfInvariantDerivationsMap (hopfKernelIdeal_isHopf j).quotientBialgHom)
      (hopfInvariantDerivationsMap j) := by
  let J := hopfKernelIdeal j
  let K := H ⧸ J
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let θH := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let θK := hopfLieVectorInvariantDerivations (k := k) (H := K)
  intro D
  constructor
  · intro hD
    let d := θH.symm D
    let p : H →ₐ[k] DualNumber k := hopfLieInfinitesimalPoint d
    have hp (a : H) : (p a).snd = Bialgebra.counitAlgHom k H (D.val a) := by
      rw [hopfLieInfinitesimalPoint_snd, ← hopfLieVectorInvariantDerivations_counit d a]
      exact congrArg (fun E : hopfInvariantDerivations k H => Bialgebra.counitAlgHom k H (E.val a))
        (θH.apply_symm_apply D)
    have hJ : J ≤ RingHom.ker p := by
      change Ideal.map (j : Q →ₐ[k] H).toRingHom _ ≤ _
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Bialgebra.counitAlgHom k Q a = 0 at ha
      change p (j a) = 0
      apply TrivSqZeroExt.ext
      · rw [hopfLieInfinitesimalPoint_fst]
        change Bialgebra.counitAlgHom k H (j a) = 0
        exact (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp j) a).trans ha
      · rw [hp, ← hopfInvariantDerivationsMap_counit j D a, hD]
        simp
    let q : K →ₐ[k] DualNumber k := Ideal.Quotient.liftₐ J p hJ
    have hq (a : H) : q (π a) = p a := rfl
    have hPoint (x : K) : (q x).fst = algebraMap k k (Bialgebra.counitAlgHom k K x) := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
      change (q (π a)).fst = _
      rw [hq, hopfLieInfinitesimalPoint_fst]
      exact congrArg (algebraMap k k) (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp π) a).symm
    let z : HopfInfinitesimalPoint k K k := ⟨q, hPoint⟩
    let x := (hopfInfinitesimalPointEquiv k K k).symm z
    have hx : hopfLieInfinitesimalPoint x = q :=
      congrArg Subtype.val ((hopfInfinitesimalPointEquiv k K k).apply_symm_apply z)
    refine ⟨θK x, hopfInvariantDerivations_ext _ _ fun a => ?_⟩
    rw [hopfInvariantDerivationsMap_counit π, hopfLieVectorInvariantDerivations_counit,
      ← hopfLieInfinitesimalPoint_snd, hx, hq, hp]
  · rintro ⟨E, rfl⟩
    apply hopfInvariantDerivations_ext
    intro a
    rw [hopfInvariantDerivationsMap_counit j, hopfInvariantDerivationsMap_counit π]
    have h := DFunLike.congr_fun (hopfKernel_mk_precompose j) a
    change π (j a) = algebraMap k K (Bialgebra.counitAlgHom k Q a) at h
    rw [h, Derivation.map_algebraMap]
    simp

/-- Differentiating a closed immersion of affine groups gives an injection. -/
theorem hopfInvariantDerivationsMap_injective_of_surjective (j : Q →ₐc[k] H)
    (hj : Surjective j) : Injective (hopfInvariantDerivationsMap j) := by
  intro D E he
  apply hopfInvariantDerivations_ext
  intro a
  obtain ⟨b, rfl⟩ := hj a
  rw [← hopfInvariantDerivationsMap_counit j D b, ← hopfInvariantDerivationsMap_counit j E b, he]

end Kernel

end

end EValuesFactorization
