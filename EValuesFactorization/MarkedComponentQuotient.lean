import EValuesFactorization.QuotientFrameMarkedBase
import WideE.ComponentTorsorQuotient

/-! Identification of a prescribed component algebra with the canonical
component subalgebra, keeping the marked inclusion into the torsor. -/

open scoped TensorProduct

namespace EValuesFactorization

open WideE

universe u

variable {k B S H Q : Type u}
  [Field k] [IsAlgClosed k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]
  [CommRing Q] [Algebra B Q]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The marked component model is the literal canonical component subalgebra
when its split chart is compatible with the original torsor chart. -/
theorem exists_equiv_markedComponentQuotient (T : AffineHopfTorsor k B S H)
    (G : ComponentHopfPresentation k H) (f : Q →ₐ[B] S) (hf : Function.Injective f)
    (e : S ⊗[B] Q ≃ₐ[S] S ⊗[k] (G.Index → k))
    (he : letI := T.group_finiteType
      ∀ z, Algebra.TensorProduct.map (AlgHom.id S S) G.inclusion (e z) =
        T.chart.symm (Algebra.TensorProduct.map (AlgHom.id S S) f z)) :
    ∃ c : Q ≃ₐ[B] componentTorsorQuotient T G,
      (componentTorsorQuotient T G).val.comp c.toAlgHom = f := by
  letI := T.group_finiteType
  letI := T.faithfullyFlat
  let R := componentTorsorQuotient T G
  let j := G.inclusion
  have hr : f.range ≤ R := by
    rintro a ⟨b, rfl⟩
    apply (mem_componentTorsorQuotient_iff T G (f b)).mpr
    refine ⟨e ((1 : S) ⊗ₜ[B] b), ?_⟩
    have h := he ((1 : S) ⊗ₜ[B] b)
    change Algebra.TensorProduct.map (AlgHom.id S S) j (e ((1 : S) ⊗ₜ[B] b)) =
      T.chart.symm ((1 : S) ⊗ₜ[B] f b) at h
    rw [T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul] at h
    exact h
  have hR : R ≤ f.range := by
    intro a ha
    obtain ⟨z, hz⟩ := (mem_componentTorsorQuotient_iff T G a).mp ha
    apply mem_subalgebra_of_one_tmul_mem_range f.range
    refine ⟨Algebra.TensorProduct.map (AlgHom.id S S) (AlgEquiv.ofInjective f hf).toAlgHom
      (e.symm z), T.chart.symm.injective ?_⟩
    let c := (AlgEquiv.ofInjective f hf).toAlgHom
    have hc : f.range.val.comp c = f := AlgHom.ext fun _ => rfl
    change T.chart.symm (((Algebra.TensorProduct.map (AlgHom.id S S) f.range.val).comp
      (Algebra.TensorProduct.map (AlgHom.id S S) c)) (e.symm z)) =
      T.chart.symm ((1 : S) ⊗ₜ[B] a)
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hc, ← he,
      AlgEquiv.apply_symm_apply, T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
    exact hz
  let c := (AlgEquiv.ofInjective f hf).trans
    (Subalgebra.equivOfEq f.range R (le_antisymm hr hR))
  exact ⟨c, AlgHom.ext fun _ => rfl⟩

end EValuesFactorization
